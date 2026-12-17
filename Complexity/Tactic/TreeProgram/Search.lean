/-
Copyright (c) 2024 Tomáš Skřivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomáš Skřivan, Yuyang Zhao
-/
module

public meta import Mathlib.Tactic.FunProp
public meta import Complexity.Tactic.TreeProgram.Attributes

/-!
Transactional candidate routing adapted from `Mathlib.Tactic.FunProp.Core`.
The theorem registry, source decomposition and theorem application remain mathlib's;
this layer makes failure rollback uniform inside the lambda and composition rule loops.
Selected implementations are also indexed by the pattern of their source, those that
`indexablePattern?` describes: a call finds them there as an instance is found, and local
certificates with such a pattern as local instances are. They, and the function rules found by
name, are compared with a request as instances are (`matchRegistered`).
-/

public meta section

initialize Lean.registerTraceClass `source.translation

/-- Maximum source-search steps, shared by recursive branch translation. -/
register_option source.maxSteps : Nat := {
  defValue := 100000
  descr := "maximum number of source translation search steps, including branch callbacks"
}

namespace Complexity.TreeProgram.Source.Search
open Lean Meta Mathlib.Meta.FunProp

/-- The diagnostic for a recursive definition `name` that the search meets without a registered
implementation. -/
def recursionMessage (name : Name) : MessageData :=
  m!"source translation: `{privateToUserName name}` needs a registered implementation \
    (register one with `[program]`, or list an equation for it in `source_fun_prop [...]`)"

/-- A rejected candidate retains its source path independently of message formatting. -/
structure Failure where
  /-- The source functions of the goals from the request down to the rejected subgoal. -/
  sourcePath : Array MessageData
  /-- The reason the subgoal was rejected. -/
  message : MessageData

/-- One user request shares fuel, diagnostics and its closed results. -/
structure Session where
  /-- Attempts are charged even when their metavariable state is rolled back. -/
  steps : IO.Ref Nat
  /-- The first unsuccessful subgoal recorded, with its source path. -/
  failure : IO.Ref (Option Failure)
  /-- The limit is read once at the outer entry. -/
  maxSteps : Nat
  /-- Results mentioning no local or metavariables, by request. They hold in every query of the
  request, including branch callbacks. -/
  results : IO.Ref (Std.HashMap Expr Expr)
  /-- The definitions the user lists for this request (`source_fun_prop [f]`, `[(· == ·)]`),
  unfolded one level where they are called or where a data projection reads a field of them, each
  with the position of its entry; a class method is unfolded as `simp` unfolds it, to the field of
  the instance it is called with. A data projection is not unfolded, listed or not. Any other
  definition is unfolded only if it is reducible; otherwise a call of it needs a listed equation or
  implementation, or a selected implementation of its own. That views, compared at default
  transparency, still see through an instance given by an ordinary definition is the present
  state, not a decision (plan W112; see `source_fun_prop`). The list holds for the whole request,
  including the callbacks of its method. -/
  definitions : NameMap Nat
  /-- The equations the user lists for this request, each a proof of `∀ xs, lhs = rhs` to be used
  from left to right, with the universe parameters it is stated in and the position of its entry,
  indexed by the keys of `lhs`, as selected implementations are by their source patterns. -/
  equations : DiscrTree (Expr × List Name × Nat)
  /-- The positions of the listed entries applied so far. -/
  used : IO.Ref (Std.HashSet Nat)
  /-- The local variables of the context the request starts in: the theorem's parameters and the
  `have`s before the call. A value mentioning no others is the same at every input; the variables
  the search introduces (an input, a branch's fields, a hoisted `let`) are not among them. -/
  parameters : FVarIdSet

/-- Start one translation request in the current local context with what the user lists for it. -/
def Session.create (definitions : NameMap Nat) (equations : DiscrTree (Expr × List Name × Nat)) :
    MetaM Session :=
  return ⟨← IO.mkRef 0, ← IO.mkRef none, source.maxSteps.get (← getOptions), ← IO.mkRef {},
    definitions, equations, ← IO.mkRef {},
    (← getLCtx).foldl (fun vars decl => vars.insert decl.fvarId) {}⟩

/-- Charge a source subgoal. This failure must not be treated as a rejected candidate. -/
def Session.step (session : Session) : MetaM Unit := do
  let steps ← session.steps.get
  if steps ≥ session.maxSteps then
    throwError "source translation: maximum number ({session.maxSteps}) of search steps exceeded"
  session.steps.set (steps + 1)

/-- Keep the first missing-specification diagnostic. -/
def Session.reject (session : Session) (path : Array Expr) (message : MessageData) :
    MetaM Unit := do
  if (← session.failure.get).isSome then return
  let path ← path.mapM fun goal =>
    addMessageContext (MessageData.ofExpr (goal.getAppArgs[4]?.getD goal))
  session.failure.set (some ⟨path, ← addMessageContext message⟩)

/-- Report the remembered reason only after all candidates have failed. -/
def Session.report {α : Type} (session : Session) : MetaM α := do
  let some failure ← session.failure.get |
    throwError "source translation: no uniform implementation found"
  let path := failure.sourcePath
  let message := if path.size ≤ 1 then failure.message else
    m!"{failure.message}\nsource path: {MessageData.joinSep path.toList " → "}"
  throwError message

/-- Restore failed attempts without refunding their search steps. -/
def checkpoint : FunPropM (FunPropM Unit) := do
  let saved ← Meta.saveState
  let state ← get
  return do
    let numSteps := (← get).numSteps
    saved.restore
    set { state with numSteps }

/-- Run a candidate, restoring search and metavariable state if it fails. -/
def attempt (action : FunPropM (Option Result)) : FunPropM (Option Result) := do
  let restore ← checkpoint
  try
    let result ← action
    if result.isNone then restore
    return result
  catch ex =>
    restore
    throw ex

variable (search : Expr → FunPropM (Option Result))

/-- Query candidates without choosing a translation stage. Local certificates come first;
registered priorities retain mathlib's specificity order for ties. -/
def functionTheorems (decl : FunPropDecl) (data : FunctionData) :
    FunPropM (Array FunctionTheorem) := do
  let locals ← getLocalTheorems decl data.getFnOrigin data.mainArgs data.args.size
  let globals ← match data.fn with
    | .const name _ => getDeclTheorems decl name data.mainArgs data.args.size
    | _ => pure #[]
  return locals ++ (globals.toList.mergeSort (fun a b => a.priority ≥ b.priority)).toArray

/-- The path of `e` from `x` through projections, outermost last (`x.2.1` has the path `[1, 0]`),
or `none` if `e` is neither `x` nor a projection of it. -/
partial def projectionPath? (env : Environment) (x e : Expr) : Option (List Nat) :=
  if e == x then some [] else match e with
    | .proj _ i base => (projectionPath? env x base).map (· ++ [i])
    | _ => do
      let info ← env.getProjectionFnInfo? e.getAppFn.constName
      guard (e.getAppNumArgs == info.numParams + 1)
      return (← projectionPath? env x e.appArg!) ++ [info.i]

/-- Whether `e` is `x` or a projection of it. -/
def isProjectionOf (env : Environment) (x e : Expr) : Bool := (projectionPath? env x e).isSome

/-- The maximal subterms of `e` that are `x` or projections of it, added to `found` with their
paths. -/
private partial def collectPaths (env : Environment) (x e : Expr)
    (found : Array (List Nat × Expr)) : Array (List Nat × Expr) :=
  if !e.containsFVar x.fvarId! then found else
  match projectionPath? env x e with
  | some path => if found.any (·.1 == path) then found else found.push (path, e)
  | none => match e with
    | .app f a => collectPaths env x a (collectPaths env x f found)
    | .lam _ t b _ | .forallE _ t b _ => collectPaths env x b (collectPaths env x t found)
    | .letE _ t v b _ => collectPaths env x b (collectPaths env x v (collectPaths env x t found))
    | .mdata _ b | .proj _ _ b => collectPaths env x b found
    | _ => found

mutual
/-- A path `s` of `x` extending one of `vars`, with that one replaced by its variable. -/
private partial def rebuildPath (env : Environment) (x : Expr) (vars : Array (List Nat × Expr))
    (s : Expr) : Expr :=
  match vars.find? (some ·.1 == projectionPath? env x s) with
  | some var => var.2
  | none => match s with
    | .proj name i base => .proj name i (rebuildPath env x vars base)
    | .app f base => .app (replacePaths env x vars f) (rebuildPath env x vars base)
    | _ => s

/-- `e` with the paths of `x` extending one of `vars` written through the variables. -/
private partial def replacePaths (env : Environment) (x : Expr) (vars : Array (List Nat × Expr))
    (e : Expr) : Expr :=
  e.replace fun s =>
    if !s.containsFVar x.fvarId! then some s else
    (projectionPath? env x s).bind fun path =>
      if vars.any (·.1.isPrefixOf path) then some (rebuildPath env x vars s) else none
end

/-- The paths of `x` that get a variable in the pattern of `body` (`sourcePattern?`): the maximal
ones in `body` that extend no other one, in the order of the paths. -/
private def patternRoots (env : Environment) (x body : Expr) : Array (List Nat × Expr) :=
  let found := collectPaths env x body #[]
  (found.filter fun e => !found.any fun d => d.1 != e.1 && d.1.isPrefixOf e.1).qsort (·.1 < ·.1)

/-- The pattern of a source function `f`, by which an implementation of `f` is indexed and
compared with a call: the body of `fun x => f x` in which each maximal path of the input (`x` or
a projection of it, as `x.1`) is a variable, the same one for the same path. A path extending
another one is written as a projection of that one's variable. The variables of the pattern play
the part of the variables bound in an instance declaration; the statement here binds only its
input, so they are read off from how the body is written. Where the whole input occurs, it is the
variable and its projections are written through it: `fun x => addSnd x x.2` has the pattern
`addSnd ?p ?p.2`, as `instance (p : ℕ × ℕ) : C (addSnd p p.2)` has. A pair used only through its
projections is read as two variables: `fun x => x.1 + x.2` has the pattern `?a + ?b`, as
`instance (a b : ℕ) : C (a + b)` has. The type of a variable is that of its path, with the paths in
it replaced in the same way, as the bound of an index in the input is; `none` where a path in that
type has no variable. Returns the pattern and the variables with their paths, in the order of the
paths. -/
def sourcePattern? (f : Expr) : MetaM (Option (Expr × Array (List Nat × Expr))) := do
  let .forallE name domain _ _ ← whnf (← inferType f) | return none
  withLocalDeclD name domain fun x => do
    let env ← getEnv
    let body := (f.beta #[x]).headBeta
    let mut vars := #[]
    for e in patternRoots env x body do
      let type := replacePaths env x vars (← inferType e.2)
      if type.containsFVar x.fvarId! then return none
      vars := vars.push (e.1, ← mkFreshExprMVar type)
    let pattern := replacePaths env x vars body
    if pattern.containsFVar x.fvarId! then return none
    return some (pattern, vars)

/-- The input at `path`, of type `type`, assembled from the values of the variables `vars` through
pairs and dependent pairs; `none` where a component has no variable and its type is neither a
product nor a `Sigma`, as a structure with fields (an implementation with such an input is not
indexed, plan W118). -/
partial def patternInput? (vars : Array (List Nat × Expr)) (path : List Nat) (type : Expr) :
    MetaM (Option Expr) := do
  if let some var := vars.find? (·.1 == path) then return some (← instantiateMVars var.2)
  let type ← whnf type
  let sigma := type.isAppOfArity ``Sigma 2
  unless sigma || type.isAppOfArity ``Prod 2 do return none
  let α := type.appFn!.appArg!
  let β := type.appArg!
  let some a ← patternInput? vars (path ++ [0]) α | return none
  let some b ← patternInput? vars (path ++ [1]) (if sigma then β.beta #[a] else β) | return none
  return some (mkApp4 (.const (type.getAppFn.constName! ++ `mk) type.getAppFn.constLevels!) α β a b)

/-- Whether `pattern` matches `e`, assigning its variables: the statement or source pattern of a
registered theorem against a request, and in the same way an assembled input against the input of
a call (`patternParts?`) and the function of a registered fact, applied, against a value
(`instantiateFact` in `Translation`). They are compared at instance transparency, as instance search
compares an instance with a goal: a definition that the request uses is not unfolded unless it is
reducible or an instance, but a class method applied to an instance may be unfolded to the
instance's field, so that `==` with one instance can match `==` with another whose field agrees.
Only the transparency is that of instance search; the rest of the configuration is Lean's default,
as in `fun_prop`. The approximations that instance search also sets (`foApprox`, `ctxApprox`) are
not taken, since the function rules compared here contain higher-order patterns. -/
def matchRegistered (pattern e : Expr) : MetaM Bool := withReducibleAndInstances (isDefEq pattern e)

/-- The source pattern (`sourcePattern?`) of an implementation `proof` where it is indexed, or as a
local certificate compared, by it. `none` for a rule, which has implementations among its
hypotheses, for a pattern that is a variable or applies one, and where a component of the input has
no variable and is neither a pair nor a dependent pair (`patternInput?`), so that a call does not
give it; such an implementation is not indexed (plan W118). The metavariables it creates are left in
place. -/
private def indexablePattern? (proof : Expr) : MetaM (Option Expr) := do
  let (xs, _, statement) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
  for x in xs do
    if ← isFunPropGoal (← inferType x) then return none
  let some (_, f) ← getFunProp? statement | return none
  let some (pattern, vars) ← sourcePattern? f | return none
  if pattern.getAppFn.isMVar then return none
  if (← patternInput? vars [] (← whnf (← inferType f)).bindingDomain!).isNone then return none
  return some pattern

/-- The keys of the pattern by which the implementation `proof` is indexed (`indexablePattern?`). -/
def patternKeys? (proof : Expr) : MetaM (Option (Array DiscrTree.Key)) := withoutModifyingState do
  let some pattern ← indexablePattern? proof | return none
  return some (← DiscrTree.mkPath pattern)

/-- Index the selected implementation `name` by the keys of its source pattern (`patternKeys?`). -/
def addSourcePattern (name : Name) (kind : AttributeKind) : MetaM Unit := do
  let some keys ← patternKeys? (← mkConstWithFreshMVarLevels name) | return
  sourcePatternExt.add (keys, name) kind

/-- fun_prop's composition theorem has one result type. A result whose type depends on the
intermediate value is composed from the programs of the two parts with
`HasProgramInO.comp_dependent`, proved after this file. -/
private def dependentComposition (outer inner : Expr) : FunPropM (Option Result) := do
  let rule := `Complexity.TreeProgram.Source.Internal.HasProgramInO.comp_dependent
  unless (← getEnv).contains rule do return none
  let goalOf (f : Expr) : MetaM Expr := do
    let growth ← mkArrow (← whnf (← inferType f)).bindingDomain! (mkConst ``Nat)
    let value := mkConst `Complexity.TreeProgram.Value
    let program ← mkFreshExprMVar
      (← mkArrow value (mkApp (mkConst `Complexity.TreeProgram.Code) value))
    mkAppM `Complexity.TreeProgram.Source.Internal.HasProgramInO
      #[f, program, ← mkFreshExprMVar growth, ← mkFreshExprMVar growth]
  let some ho ← search (← goalOf outer) | return none
  let some hi ← search (← goalOf inner) | return none
  return some ⟨← mkAppM rule #[hi.proof, ho.proof]⟩

/-- Mathlib supplies rule indexing and theorem application; only attempts are transactional. -/
def lambdaRules (decl : FunPropDecl) (kind : LambdaTheoremType) (goal : Expr)
    (functions : Option (Expr × Expr) := none) : FunPropM (Option Result) := do
  if kind == .comp then
    if let some (outer, inner) := functions then
      if let .forallE _ _ result _ ← whnf (← inferType outer) then
        if result.hasLooseBVars then
          -- A projection of the input is a subtree of its code, read by the structural stage.
          if ← lambdaTelescope (goal.getArg! decl.funArgId) fun xs body => do
              return xs.size == 1 && isProjectionOf (← getEnv) xs[0]! body then
            return none
          return ← attempt (dependentComposition search outer inner)
  let saved := sourceSavedImplementationExt.getState (← getEnv)
  let thms ← getLambdaTheorems decl.funPropName kind
  let thms := thms.filter (fun thm => saved.contains thm.thmName) ++
    thms.filter (fun thm => !saved.contains thm.thmName)
  for thm in thms do
    let hints ← match thm.thmArgs, functions with
      | .comp i j, some (f, g) => pure #[(i, f), (j, g)]
      | .comp .., none => throwError "missing composition arguments"
      | _, _ => pure #[]
    if let some result ← attempt <|
        tryTheoremWithHint? goal (.decl thm.thmName) hints search then
      return some result
  return none

/-- Apply the registered theorem `proof` (from `origin`), with arguments `xs` and statement
`statement`, to `goal` where the statement matches the request (`matchRegistered`); its hypotheses
are found by the search and the discharger. -/
private def applyRegistered? (goal proof statement : Expr) (xs : Array Expr)
    (origin : Mathlib.Meta.FunProp.Origin) : FunPropM (Option Result) := do
  unless ← matchRegistered statement goal do return none
  unless ← synthesizeArgs origin xs search do return none
  return some ⟨← instantiateMVars (mkAppN proof xs)⟩

/-- Apply a registered theorem without a source pattern, a function rule or a morphism theorem, to
`goal` (`applyRegistered?`). -/
private def tryRegistered? (goal : Expr) (origin : Mathlib.Meta.FunProp.Origin) :
    FunPropM (Option Result) := do
  let proof ← origin.getValue
  let (xs, _, statement) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
  applyRegistered? search goal proof statement xs origin

/-- The arguments and statement of the implementation `proof` where the pattern of its source
(`sourcePattern?`) matches the call `data` (`matchRegistered`), and `(outer, inner)`: the source and
the input of the implementation assembled from the values of the variables, as a function of
`data`'s input. `none` for the second component where that input is `data`'s input itself, compared
in the same way (so `(y.1, y.2)` is `y` on a product, but not on a structure with two fields). -/
private def patternParts? (data : FunctionData) (proof : Expr) :
    MetaM (Option (Array Expr × Expr × Option (Expr × Expr))) := do
  let (xs, _, statement) ← forallMetaTelescope (← instantiateMVars (← inferType proof))
  let some (_, f) ← getFunProp? statement | return none
  let some (pattern, vars) ← sourcePattern? f | return none
  unless ← matchRegistered pattern (Mor.mkAppN data.fn data.args) do return none
  let outer ← instantiateMVars f
  if outer.hasExprMVar || outer.containsFVar data.mainVar.fvarId! then return none
  let some input ← patternInput? vars [] (← whnf (← inferType outer)).bindingDomain! |
    return none
  if input.hasExprMVar then return none
  if ← matchRegistered input data.mainVar then return some (xs, statement, none)
  return some (xs, statement, some (outer, ← mkLambdaFVars #[data.mainVar] input))

/-- Apply the implementation `proof` (from `origin`) to `goal`, whose source is `data`, where the
pattern of its source (`sourcePattern?`) matches `data` (`matchRegistered`): the input of the
implementation, assembled from the variables' values, is computed first (`inner`). In that
composition the hypothesis on the registered source (`outer`) is met by the matched implementation
itself, which only has its own hypotheses searched, as an instance selected by instance search
does; the source is not searched again. Where the input is `data`'s input itself, the
implementation applies directly, its statement compared with `goal` in the same way
(`patternParts?`). -/
private def tryPattern? (decl : FunPropDecl) (goal : Expr) (data : FunctionData) (proof : Expr)
    (origin : Mathlib.Meta.FunProp.Origin) : FunPropM (Option Result) := do
  let some (xs, statement, parts) ← patternParts? data proof | return none
  if let some (outer, inner) := parts then
    let matched (g : Expr) : FunPropM (Option Result) := do
      let some (_, f) ← getFunProp? g | search g
      if (← instantiateMVars f) == outer then applyRegistered? search g proof statement xs origin
      else search g
    return ← lambdaRules matched decl .comp goal (some (outer, inner))
  applyRegistered? search goal proof statement xs origin

/-- The implementations compared by their source pattern for a call with body `body`, kept as
instance search keeps instances: those that the index `sourcePatternExt` gives for `body`, then the
local certificates of the property `decl` with a pattern (`indexablePattern?`), in the order of the
local context and not filtered by keys, as local instances are not. They are tried from the last
one (`functionRules`). -/
private def patternCandidates (decl : FunPropDecl) (body : Expr) :
    MetaM (Array (Expr × Mathlib.Meta.FunProp.Origin)) := do
  let mut found := #[]
  for name in ← (sourcePatternExt.getState (← getEnv)).1.getMatch body do
    found := found.push (← mkConstWithFreshMVarLevels name, .decl name)
  for hyp in ← getLCtx do
    if hyp.isAuxDecl then continue
    unless (← instantiateMVars hyp.type).getForallBody.isAppOf decl.funPropName do continue
    if (← withoutModifyingState (indexablePattern? hyp.toExpr)).isSome then
      found := found.push (hyp.toExpr, .fvar hyp.fvarId)
  return found

private def generalRules (goal : Expr) (thms : Array GeneralTheorem) :
    FunPropM (Option Result) := do
  for thm in thms do
    if let some result ← attempt <| tryRegistered? search goal (.decl thm.thmName) then
      return some result
  return none

private def removeArg (decl : FunPropDecl) (goal : Expr) (data : FunctionData) :
    FunPropM (Option Result) := do
  let some last := data.args.back? | return none
  if last.coe.isSome then
    if let some result ← generalRules search goal (← getMorphismTheorems goal) then
      return some result
    match ← data.isMorApplication with
    | .underApplied => return ← lambdaRules search decl .pi goal
    | .exact => return none
    | .none => throwError "invalid morphism application"
    | .overApplied => pure ()
  let .comp f g ← data.peeloffArgDecomposition | return none
  lambdaRules search decl .comp goal (some (f, g))

/-- Whether a theorem from `origin` is compared by its pattern: an indexed one, or a local
certificate among the pattern `candidates`. -/
private def hasPattern (indexed : NameSet)
    (candidates : Array (Expr × Mathlib.Meta.FunProp.Origin)) : Mathlib.Meta.FunProp.Origin → Bool
  | .decl name => indexed.contains name
  | .fvar id => candidates.any (·.2 == .fvar id)

/-- The function rules for the call `data`. First the implementations compared by their source
pattern (`patternCandidates`, `tryPattern?`), tried as instances are, from the last one: a later
local certificate first, then a selected implementation reached through keys rather than
variables, and a later one in the same place. Then, for the other theorems among `thms`, the small
routing part of mathlib's `tryTheorems`, using transactional lambda rules; a theorem with a source
pattern applied to as many arguments as the call is compared only by its pattern. -/
def functionRules (decl : FunPropDecl) (goal : Expr) (data : FunctionData)
    (thms : Array FunctionTheorem) : FunPropM (Option Result) := do
  let candidates ← patternCandidates decl (Mor.mkAppN data.fn data.args)
  for c in candidates.reverse do
    if let some r ← attempt (tryPattern? search decl goal data c.1 c.2) then return some r
  let indexed := (sourcePatternExt.getState (← getEnv)).2
  for thm in thms do
    let result ← attempt do
      match compare thm.appliedArgs data.args.size with
      | .lt => removeArg search decl goal data
      | .gt => lambdaRules search decl .pi goal
      | .eq =>
        if hasPattern indexed candidates thm.thmOrigin then return none
        if thm.form == .comp then return ← tryRegistered? search goal thm.thmOrigin
        let parts ← if thm.mainArgs.size == data.mainArgs.size then do
            match ← data.decomposition with
            | .comp f g => pure (some (f, g))
            | _ => return ← tryRegistered? search goal thm.thmOrigin
          else data.decompositionOverArgs thm.mainArgs
        let some (f, g) := parts | return none
        lambdaRules search decl .comp goal (some (f, g))
    if result.isSome then return result
  return none

/-- The name of the input pairing `x` with the variable `y` bound by a `let`. -/
private def pairName (xName yName : Name) : Name :=
  Name.mkSimple (xName.eraseMacroScopes.toString ++ yName.eraseMacroScopes.toString)

/-- The parts of `fun x => let y : T x := v x; b x y` when the type of the value depends on the
input: a product cannot hold the value next to the input, so they are paired in `Σ x, T x`, as
`fun p => b p.1 p.2` after `fun x => ⟨x, v x⟩`. -/
private def dependentLetParts (xName : Name) (xType : Expr) (yName : Name)
    (yType yValue yBody : Expr) : MetaM (Expr × Expr) := do
  let family := Expr.lam xName xType yType .default
  let pairType ← mkAppM ``Sigma #[family]
  let inner ← withLocalDeclD xName xType fun x => do
    mkLambdaFVars #[x] (← mkAppOptM ``Sigma.mk #[xType, family, x, yValue.instantiate1 x])
  let outer ← withLocalDeclD (pairName xName yName) pairType fun p => do
    mkLambdaFVars #[p] (yBody.instantiate #[← mkAppM ``Sigma.snd #[p], ← mkAppM ``Sigma.fst #[p]])
  return (outer, inner)

/-- The parts of `fun x => let y : T x := v x; b x y` when the body needs the value of `y`, not only
its type: Lean abstracts a proof under the `let` with the variable replaced by its value, so
`let i := Fin.last x.2; ⟨i.val, by omega⟩` holds a proof of `↑(Fin.last x.2) < x.2 + 2`, which is
not one about a variable `i`. The input of the outer function carries the value's equation, as the
input of a branch of a `match` does (`CaseView.Branch`): it is `{p : Σ x, T x // v p.1 = p.2}`,
built as `fun x => ⟨⟨x, v x⟩, rfl⟩`. The outer function is the body with `x` read as `p.1.1` and
`y` as `withProgram (v p.1.1) p.1.2 p.2`, whose value is `v p.1.1`: the body type-checks as with the
value substituted, its proofs unchanged, and the translation computes the marked value by reading
`p.1.2`. `withProgram` is declared in a file that this one does not import. -/
private def valueLetParts (xName : Name) (xType : Expr) (yName : Name)
    (yType yValue yBody : Expr) : MetaM (Option (Expr × Expr)) := do
  let marker := `Complexity.TreeProgram.Source.withProgram
  unless (← getEnv).contains marker do return none
  let family := Expr.lam xName xType yType .default
  let pairType ← mkAppM ``Sigma #[family]
  let property ← withLocalDeclD `p pairType fun p => do
    let value := yValue.instantiate1 (← mkAppM ``Sigma.fst #[p])
    mkLambdaFVars #[p] (← mkEq value (← mkAppM ``Sigma.snd #[p]))
  let input ← mkAppM ``Subtype #[property]
  let inner ← withLocalDeclD xName xType fun x => do
    let value := yValue.instantiate1 x
    let pair ← mkAppOptM ``Sigma.mk #[xType, family, x, value]
    mkLambdaFVars #[x] (← mkAppOptM ``Subtype.mk #[pairType, property, pair, ← mkEqRefl value])
  let outer ← withLocalDeclD (pairName xName yName) input fun p => do
    let pair ← mkAppM ``Subtype.val #[p]
    let x ← mkAppM ``Sigma.fst #[pair]
    let y ← mkAppM marker
      #[yValue.instantiate1 x, ← mkAppM ``Sigma.snd #[pair], ← mkAppM ``Subtype.property #[p]]
    mkLambdaFVars #[p] (yBody.instantiate #[y, x])
  return some (outer, inner)

/-- Translate `fun x => let y : T x := v x; b x y` as the Lean compiler compiles a `let`
(`ToLCNF.visitLet`): a proof, a proposition or a type is substituted, and data is computed once.
An unused value is dropped and a closed one bound outside the request. Otherwise the request is
the composition of the value, paired with the input, with the body as a function of the pair, `y` an
ordinary variable there (`lambdaRules`): a product holds the pair, a `Σ x, T x` where the type of
the value depends on the input (`dependentLetParts`), and a body that does not use the input takes
the value alone. Where the body needs the value of `y`, not only its type, the pair also carries
the value's equation (`valueLetParts`). -/
def letRule (decl : FunPropDecl) (goal fn : Expr) : FunPropM (Option Result) := do
  let .lam xName xType (.letE yName yType yValue yBody _) xBi := fn |
    throwError "expected a source let"
  let yType := yType.consumeMData.headBeta
  let yValue := yValue.consumeMData
  let yBody := yBody.consumeMData
  let source (body : Expr) := goal.setArg decl.funArgId (.lam xName xType body xBi)
  if !yBody.hasLooseBVar 0 then
    return ← search (source (yBody.lowerLooseBVars 1 1))
  if !yValue.hasLooseBVar 0 && !yType.hasLooseBVar 0 then
    return ← search (mkLet yName yType yValue (source (yBody.swapBVars 0 1)))
  if ← withLocalDecl xName xBi xType fun x => do
      let type := yType.instantiate1 x
      isProp type <||> isTypeFormerType type then
    return ← search (source (yBody.instantiate1 yValue))
  let (f, g) ← if ← isTypeCorrect (.lam xName xType (.lam yName yType yBody .default) xBi) then
      if yType.hasLooseBVar 0 then dependentLetParts xName xType yName yType yValue yBody
      else if yBody.hasLooseBVar 1 then do
        let f ← mkUncurryFun 2 (.lam xName xType (.lam yName yType yBody default) xBi)
        -- At the universes of the types: a universe left as a metavariable is never assigned, and
        -- an instance problem on the pair then gets stuck.
        let pair := mkConst ``Prod.mk [← getDecLevel xType, ← getDecLevel yType]
        let g := .lam xName xType (mkAppN pair #[xType, yType, .bvar 0, yValue]) default
        pure (f, g)
      else pure (.lam yName yType yBody default, .lam xName xType yValue default)
    else
      let some parts ← valueLetParts xName xType yName yType yValue yBody | return none
      pure parts
  lambdaRules search decl .comp goal (some (f, g))

end Complexity.TreeProgram.Source.Search
