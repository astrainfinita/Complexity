/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Tactic.TreeProgram.Rules
public import Complexity.Tactic.TreeProgram.Recursion
public import Complexity.Tactic.Dominated.Basic
public import Complexity.Tactic.TreeProgram.Views
public meta import Complexity.Tactic.TreeProgram.Search
public meta import Complexity.Tactic.TreeProgram.Environment
public import Complexity.Models.TreeMachine.Language.Derive
public meta import Complexity.Models.TreeMachine.Language.Semantics
public import Complexity.Resources.TreeMachine.Program
public import Complexity.Classes.Functions.Basic
public import Complexity.Classes.TreeFunctions.UnitTime
public import Complexity.Encoding.TreeSize
public meta import Lean.Meta.Match.MatcherApp.Transform
public meta import Lean.Meta.RecExt
public meta import Complexity.Tactic.Hole
public import Complexity.Tactic.TreeProgram.Match
public meta import Complexity.Tactic.TreeProgram.Match
public import Complexity.Tactic.TreeProgram.Assembly
public meta import Complexity.Tactic.TreeProgram.Assembly

/-! # Certified translation of Lean source functions

Translation selects one program by composing implementation rules. The growth of the result is
the one stated by those rules; it is never recomputed from a finished implementation term.
-/

@[expose] public section

open Complexity TreeProgram

namespace Complexity.TreeProgram.Source

open Internal (HasProgramInO)

/-- Compile a fixed source program with budgets indexed by its actual input. -/
theorem Implements.computableWithin {α β : Type*}
    [UniqueEncoding Tree α] [UniqueEncoding Tree β]
    {p : Value → Code Value} {f : α → β} {b : Bounds α} {time space : α → ℕ}
    (hp : Implements p f b)
    (hb : ∀ x, b.time x + 4 ≤ time x ∧ max ⌜x⌝ₜ.size (b.peak x) + 2 ≤ space x) :
    TimeSpaceModel.tree.ComputableWithin f time
      (fun x => (p .input).registers * space x) := by
  refine ⟨_, ⟨(p .input).registers, inferInstance, _, inferInstance,
    (p .input).compile, rfl⟩, ?_⟩
  apply Encoding.Computes.iff_of_uniqueEncoding.mpr
  intro x
  have hr := (hp.2 .input 1 (Function.update (fun _ => Tree.nil) 0 ⌜x⌝ₜ) x
    le_rfl (by simp)).mono le_rfl (Nat.le_max_right ⌜x⌝ₜ.size _) (fun _ _ h => h.1)
  exact (hr.compile (Nat.le_max_left _ _)).mono (hb x).1
    (Nat.mul_le_mul_left _ (hb x).2)

namespace Internal.HasProgramInO

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β] {f : α → β}
  {program : Value → Code Value} {t p : α → ℕ}

/-- Keep loading, controller and peak costs when hiding the fixed machine's register factor. -/
theorem computableIn (hf : HasProgramInO f program t p) :
    TimeSpaceModel.tree.ComputableIn f IsO(fun x => t x + 4)
      IsO(fun x => max ⌜x⌝ₜ.size (p x) + 2) := by
  obtain ⟨b, h, ht, hp⟩ := hf.sound
  exact ⟨fun x => b.time x + 4,
    fun x => (program .input).registers * (max ⌜x⌝ₜ.size (b.peak x) + 2),
    h.computableWithin (fun _ => ⟨le_rfl, le_rfl⟩), ht.add (Dominated.refl _),
    (((Dominated.refl _).max hp).add (Dominated.refl _)).const_mul_left _⟩

/-- Compare the input budgets at the machine boundary. Loading and storage overheads remain
explicit. -/
theorem computableIn_of_dominated {T S : α → ℕ} (hf : HasProgramInO f program t p)
    (ht : Dominated (fun x => t x + 4) T)
    (hp : Dominated (fun x => max ⌜x⌝ₜ.size (p x) + 2) S) :
    TimeSpaceModel.tree.ComputableIn f IsO(T) IsO(S) :=
  hf.computableIn.mono (fun _ h => h.trans ht) (fun _ h => h.trans hp)

end Internal.HasProgramInO

end Complexity.TreeProgram.Source

namespace Complexity

namespace TreeProgram.Source.Internal.HasProgramInO

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β]
  {f : α → β} {program : Value → Code Value} {t p : α → ℕ} {T S : ℕ → ℕ}

theorem mem_fdtisp (hf : HasProgramInO f program (fun x => T ⌜x⌝ₜ.size) (fun x => S ⌜x⌝ₜ.size))
    (input : Dominated (fun x : α => ⌜x⌝ₜ.size) (fun x => S ⌜x⌝ₜ.size))
    (time_overhead : Dominated (fun _ : α => 4) (fun x => T ⌜x⌝ₜ.size))
    (space_overhead : Dominated (fun _ : α => 2) (fun x => S ⌜x⌝ₜ.size)) :
    f ∈ FDTISP .tree T S :=
  (hf.computableIn_of_dominated
    ((Dominated.refl _).add_same time_overhead)
    ((input.max_same (Dominated.refl _)).add_same space_overhead)).mem_fdtisp

/-- Compare the structural growth with the scale functions at the model boundary. -/
theorem mem_fdtisp_of_dominated (hf : HasProgramInO f program t p)
    (ht : Dominated (fun x => t x + 4) (fun x => T ⌜x⌝ₜ.size))
    (hp : Dominated (fun x => max ⌜x⌝ₜ.size (p x) + 2) (fun x => S ⌜x⌝ₜ.size)) :
    f ∈ FDTISP .tree T S :=
  (hf.computableIn_of_dominated ht hp).mem_fdtisp

/-- Exact-size envelopes are used only where an eventual scale comparison is required.
This permits finite input types to inhabit a zero eventual class without weakening their
all-input program or machine specifications. -/
theorem mem_fdtisp_of_sizeEnvelope (hf : HasProgramInO f program t p)
    (ht : DominatedAtTop (sizeEnvelope (fun x => t x + 4)) T)
    (hp : DominatedAtTop (sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2)) S) :
    f ∈ FDTISP .tree T S := by
  have hm := hf.computableIn.mono
    (fun _ h => h.trans (Dominated.of_le (le_sizeEnvelope (fun x => t x + 4))))
    (fun _ h => h.trans (Dominated.of_le (le_sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2))))
  exact FDTISP.mono ht hp hm.mem_fdtisp

/-- The usual positive powers of encoding size absorb the model's input storage,
fixed controller overheads and fixed register factor. -/
theorem mem_fdtisp_pow {t s : ℕ}
    (hf : HasProgramInO f program (fun x => ⌜x⌝ₜ.size ^ t) (fun x => ⌜x⌝ₜ.size ^ s))
    (hs : 0 < s) : f ∈ FDTISP .tree (fun n => n ^ t) (fun n => n ^ s) := by
  apply hf.mem_fdtisp
  · exact Dominated.of_le fun x => Nat.le_self_pow (by omega) _
  · exact Dominated.const_of_pos 4 (fun x => Nat.pow_pos (Tree.size_pos ⌜x⌝ₜ))
  · exact Dominated.const_of_pos 2 (fun x => Nat.pow_pos (Tree.size_pos ⌜x⌝ₜ))

/-- A time growth polynomial in the input code size gives polynomial time, with no degree
written. -/
theorem mem_fp (hf : HasProgramInO f program t p) (ht : IsPoly (fun x => ⌜x⌝ₜ.size) t) :
    f ∈ FP .tree := by
  obtain ⟨d, ht⟩ := ht
  have h := hf.mem_fdtisp_of_dominated (T := fun n => (n + 1) ^ d)
    (S := sizeEnvelope fun x => max ⌜x⌝ₜ.size (p x) + 2)
    (ht.add_same (Dominated.const_of_pos 4 fun _ => Nat.pow_pos (Nat.succ_pos _)))
    (Dominated.of_le (le_sizeEnvelope _))
  exact FP.of_isPoly (FDTISP.subset_time h) ⟨d, .refl _⟩

/-- Time and peak growths polynomial in the input code size give polynomial time in the size-cost
model, which charges each step by the size of its trees, with no degree written. -/
theorem mem_fp_sizeCost (hf : HasProgramInO f program t p) (ht : IsPoly (fun x => ⌜x⌝ₜ.size) t)
    (hp : IsPoly (fun x => ⌜x⌝ₜ.size) p) : f ∈ FP .sizeCostTree := by
  obtain ⟨d, ht⟩ := ht
  obtain ⟨e, hp⟩ := hp
  have hpos (x : α) : 0 < ⌜x⌝ₜ.size + 1 := Nat.succ_pos _
  have hs : Dominated (fun x : α => ⌜x⌝ₜ.size) fun x => (⌜x⌝ₜ.size + 1) ^ (e + 1) :=
    Dominated.of_le fun x => (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero e) _)
  have h := hf.mem_fdtisp_of_dominated (T := fun n => (n + 1) ^ d)
    (S := fun n => (n + 1) ^ (e + 1))
    (ht.add_same (Dominated.const_of_pos 4 fun _ => Nat.pow_pos (Nat.succ_pos _)))
    ((hs.max_same (hp.mono_pow (Nat.le_succ e) hpos)).add_same
      (Dominated.const_of_pos 2 fun _ => Nat.pow_pos (Nat.succ_pos _)))
  exact FP.of_isPoly
    (FDTISP.subset_time (TreeMachine.fdtisp_unitTime_subset_sizeCost _ _ h)) (by dominated)

end TreeProgram.Source.Internal.HasProgramInO

/-- A program with time polynomial in a measure polynomial in the input code size gives
polynomial time. The condition on the measure is closed by `dominated` unless given. -/
theorem TreeProgram.Source.HasProgramIn.mem_fp {α β : Type*} [UniqueEncoding Tree α]
    [UniqueEncoding Tree β] {f : α → β} {program : Value → Code Value} {s : α → ℕ}
    {P : (α → ℕ) → Prop} (h : HasProgramIn f program (IsPoly s) P)
    (hs : IsPoly (fun x => ⌜x⌝ₜ.size) s := by dominated) : f ∈ FP .tree :=
  h.hasProgramInO.mem_fp (IsPoly.comp (h := id) h.time_spec hs)

/-- A program with time and peak polynomial in measures polynomial in the input code size gives
polynomial time in the size-cost model. The conditions on the measures are closed by `dominated`
unless given. -/
theorem TreeProgram.Source.HasProgramIn.mem_fp_sizeCost {α β : Type*} [UniqueEncoding Tree α]
    [UniqueEncoding Tree β] {f : α → β} {program : Value → Code Value} {s s' : α → ℕ}
    (h : HasProgramIn f program (IsPoly s) (IsPoly s'))
    (hs : IsPoly (fun x => ⌜x⌝ₜ.size) s := by dominated)
    (hs' : IsPoly (fun x => ⌜x⌝ₜ.size) s' := by dominated) : f ∈ FP .sizeCostTree :=
  h.hasProgramInO.mem_fp_sizeCost (IsPoly.comp (h := id) h.time_spec hs)
    (IsPoly.comp (h := id) h.peak_spec hs')

/-! The exits of an implementation within `O(t)` and `O(p)` are those of the form the translation
composes, with the same growths. -/

namespace TreeProgram.Source.HasProgramIn

open Internal (HasProgramInO)

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β]
  {f : α → β} {program : Value → Code Value} {t p : α → ℕ} {T S : ℕ → ℕ}

theorem computableIn (h : HasProgramIn f program IsO(t) IsO(p)) :
    TimeSpaceModel.tree.ComputableIn f IsO(fun x => t x + 4)
      IsO(fun x => max ⌜x⌝ₜ.size (p x) + 2) :=
  h.toHasProgramInO.computableIn

theorem mem_fdtisp_of_sizeEnvelope (h : HasProgramIn f program IsO(t) IsO(p))
    (ht : DominatedAtTop (sizeEnvelope (fun x => t x + 4)) T)
    (hp : DominatedAtTop (sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2)) S) :
    f ∈ FDTISP .tree T S :=
  h.toHasProgramInO.mem_fdtisp_of_sizeEnvelope ht hp

theorem mem_fdtisp_pow {t s : ℕ}
    (h : HasProgramIn f program IsO(fun x => ⌜x⌝ₜ.size ^ t) IsO(fun x => ⌜x⌝ₜ.size ^ s))
    (hs : 0 < s) : f ∈ FDTISP .tree (fun n => n ^ t) (fun n => n ^ s) :=
  h.toHasProgramInO.mem_fdtisp_pow hs

end TreeProgram.Source.HasProgramIn

end Complexity

end

public meta section

namespace Complexity.TreeProgram.Source

open Internal (HasProgramInO)

/-- What the user lists for a translation request, as `source_fun_prop [f, (· == ·), h, ← h', hg]`:
definitions to unfold, class methods among them by name or notation, equations to rewrite calls
with and implementations to use (`withListed`). -/
syntax sourceEntries := " [" withoutPosition(Lean.Parser.Tactic.simpLemma,*,?) "]"

/-- Compose source-function implementations and their growth.
`[…]` lists what the translation may use beyond the selected implementations, before them: a
definition is unfolded one level where it is called, also where a data projection reads a field of
it (`[r]` for `r.finish`), a class method (`BEq.beq` or `(· == ·)`) to the field of the instance it
is called with, a call matching the left side of a listed equation `∀ xs, lhs = rhs` (`←` for the
other direction) is replaced by the right side, and a listed implementation is used as a local one;
an entry that is not used is an error. A data projection such as `Recursion.finish` is not
unfolded, listed or not. Any other definition, the source function itself included, is unfolded
only if it is reducible:
`source_fun_prop [f]` translates `f` from its definition. That views still compare their left
sides with a call at default transparency, so that an instance given by an ordinary definition is
seen through, is the present state (plan W112); so is that a listed definition inside a constructor
built in one step is unfolded only as a request of its own, which costs a pairing (plan W126).
`using recursion (…)` and `using loop (…)` compile the source by that method from the given
callbacks, leaving the method's obligations as goals. The growth comparisons left are closed by
`dominated` when it closes them completely, or by the discharger given as `(disch := tac)`,
such as `(disch := dominated [f])`; the others remain as goals. -/
syntax (name := sourceFunProp) "source_fun_prop" (Lean.Parser.Tactic.discharger)?
  (sourceEntries)? : tactic

open Lean Meta in
/-- `proof` as a proof of `type`: itself when the types agree reducibly, otherwise an auxiliary
theorem stated at `type`, which the kernel checks. A variable bound by `let` is replaced there by
its value: the types may agree only through it, as a source `let f := g; f x` agrees with `g x`. -/
def typedSourceProof (type proof : Lean.Expr) : MetaM Lean.Expr := do
  if ← withReducible (isDefEq type (← inferType proof)) then return proof
  mkAuxTheorem type proof (zetaDelta := true)

open Lean Meta in
/-- The arguments of a goal `HasProgramInO f program time peak`, with its implicit types and
encodings. -/
def sourceGoalArgs (goal : MVarId) : MetaM (Array Lean.Expr) := do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``HasProgramInO 8 do
    throwError "source translation: expected HasProgramInO, got {target}"
  return target.getAppArgs

open Lean Meta in
/-- The projection information of `name` if it is a class method. -/
private def classMethodInfo? (name : Name) : MetaM (Option ProjectionFunctionInfo) :=
  return (← getProjectionFnInfo? name).filter (·.fromClass)

open Lean Meta in
/-- The position of the structure in a call of a data projection `fn` with `numArgs` arguments,
such as that of `x` in `x.1` and of `r` in `r.finish y`. -/
private def dataProjectionStructure? (fn : Lean.Expr) (numArgs : Nat) : MetaM (Option Nat) := do
  let .const name _ := fn | return none
  let some info ← getProjectionFnInfo? name | return none
  return if !info.fromClass && info.numParams < numArgs then some info.numParams else none

open Lean Meta in
/-- The structure that a chain `e` of data projections reads from, innermost, with `e` as a
function of it: `b` in `b.f`, which is `A.f b.toA` for `structure B extends A`, `someDef` in
`someDef.2.1`, and `r` in `(r.foo y).bar`; `e` itself where it is not a call of a data projection.
A class projection ends the chain. -/
private partial def innermostStructure (e : Lean.Expr) :
    MetaM (Lean.Expr × (Lean.Expr → Lean.Expr)) := do
  let some i ← dataProjectionStructure? e.getAppFn e.getAppNumArgs | return (e, id)
  let (s, rebuild) ← innermostStructure (e.getArg! i)
  return (s, fun s => e.setArg i (rebuild s))

open Lean Meta Mathlib.Meta.FunProp in
/-- Unfold a call `d` of a definition the user lists for this request: the source function
replacing the call. A definition is unfolded one level, a recursive one not at all. A class method
is unfolded as `simp [BEq.beq]` does, at instance transparency, to the field of the instance it is
called with, at every instance where this exposes a field; elsewhere the call is left to the other
rules. A data projection itself is not unfolded, listed or not: that gives the bare projection,
which the normal form turns back into the call. Its structure, innermost in a chain of data
projections (`innermostStructure`), is unfolded if it is a call of a listed definition, as
`simp only [f]` does: its fields may be functions, which have no code, so that it cannot be
computed first. -/
private def unfoldListed? (session : Search.Session) (d : FunctionData) :
    MetaM (Option Lean.Expr) := do
  -- The call `e` of `fn`.
  let unfoldCall (fn e : Lean.Expr) : MetaM (Option Lean.Expr) := do
    let .const name _ := fn | return none
    let some entry := session.definitions.find? name | return none
    let info ← getProjectionFnInfo? name
    if info.any (!·.fromClass) then return none
    let some body ← if info.isSome then withReducibleAndInstances (unfoldDefinition? e)
        else if ← isRecursiveDefinition name then pure none
        else unfoldDefinition? e
      | return none
    session.used.modify (·.insert entry)
    return some body
  if let some i ← dataProjectionStructure? d.fn d.args.size then
    let (s, rebuild) ← innermostStructure d.args[i]!.expr
    let some s ← unfoldCall s.getAppFn s | return none
    let args := d.args.set! i { d.args[i]! with expr := rebuild s }
    return some (← mkLambdaFVars #[d.mainVar] (Mor.mkAppN d.fn args))
  let some body ← unfoldCall d.fn (Mor.mkAppN d.fn d.args) | return none
  return some (← mkLambdaFVars #[d.mainVar] body)

open Lean Meta Mathlib.Meta.FunProp in
/-- Unfold a call `d` of a definition the user does not list, as notation: only a reducible
definition, since the cost of any other is that of its own selected implementation. The source
function replacing the call. A data projection is not unfolded, as in `unfoldListed?`. -/
private def unfoldReducible? (d : FunctionData) : MetaM (Option Lean.Expr) := do
  if (← dataProjectionStructure? d.fn d.args.size).isSome then return none
  let some body ← withReducible (unfoldDefinition? (Mor.mkAppN d.fn d.args)) | return none
  return some (← mkLambdaFVars #[d.mainVar] body)

open Lean Meta Mathlib.Meta.FunProp in
/-- The definition that a call `d` without a selected implementation is reported by
(`selectionMessage`): the called definition, or for a data projection, which reads a field of its
structure, where that structure does not depend on the input, the definition giving it, innermost
in a chain of data projections (`innermostStructure`); then also the field read, the projection
applied up to its structure. Such a structure is unfolded only if listed, as its fields may be
functions, which have no code. A structure computed from the input is computed first, by the
composition, and nothing is reported here: in `(r.foo x).bar` the request for `r.foo x` comes
first, so that a selected implementation of `r.foo` is used. -/
private def reportedDefinition? (d : FunctionData) :
    MetaM (Option (Name × Option Lean.Expr)) := do
  let .const name _ := d.fn | return none
  let some i ← dataProjectionStructure? d.fn d.args.size |
    return if (← getConstInfo name).isDefinition then some (name, none) else none
  if d.args[i]!.expr.containsFVar d.mainVar.fvarId! then return none
  let (s, _) ← innermostStructure d.args[i]!.expr
  let .const structName _ := s.getAppFn | return none
  unless (← getConstInfo structName).isDefinition do return none
  return some (structName, some (Mor.mkAppN d.fn (d.args.take (i + 1))))

open Lean Meta Mathlib.Meta.FunProp in
/-- The first equation the user lists for this request whose left side matches the call `d`: the
source function given by its right side, and the equation of that function with the call's. As a
selected implementation is, an equation is found by the keys of its left side and compared with the
call at instance transparency (`Search.matchRegistered`). Without the keys an equation could match
its own right side: `max n m` agrees with `if n ≤ m then m else n` at instance transparency, so
`Nat.max_def` would rewrite that `if` again. As with `simp`, the call may pass more arguments
than the left side has, so that an equation of functions `f = g` is used at `f a b`; and an equation
with an argument that the call does not determine, such as a hypothesis, or with an instance that
is not found, does not apply. The arguments of the call take the place of the equation's variables
in the right side, each as often as its variable occurs there. -/
private def rewriteListed? (session : Search.Session) (d : FunctionData) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let call := Mor.mkAppN d.fn d.args
  let candidates := (← session.equations.getMatchWithExtra call).qsort (·.1.2.2 < ·.1.2.2)
  for ((proof, params, entry), extra) in candidates do
    let proof := proof.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
    let result ← commitWhenSome? do
      let (xs, binders, type) ← forallMetaTelescope (← inferType proof)
      let some (_, lhs, rhs) := type.eq? | return none
      unless ← Search.matchRegistered lhs (call.stripArgsN extra) do return none
      synthAppInstances `source_fun_prop default xs binders (synthAssignedInstances := false)
        (allowSynthFailures := true)
      -- The arguments of the call beyond the left side.
      let rest := call.getBoundedAppArgs extra
      let proof ← instantiateMVars (← rest.foldlM mkCongrFun (proof.beta xs))
      if proof.hasExprMVar then return none
      let source ← mkLambdaFVars #[d.mainVar] ((← instantiateMVars rhs).beta rest)
      let h ← mkFunExt (← mkLambdaFVars #[d.mainVar] (← mkEqSymm proof))
      return some (source, ← mkExpectedTypeHint h (← mkEq source (← d.toExpr)))
    if result.isSome then
      session.used.modify (·.insert entry)
      return result
  return none

open Lean Meta in
/-- A program request whose program and growth are left to the selected rules. -/
def programGoal (f : Lean.Expr) : MetaM Lean.Expr := do
  let growth ← mkArrow (← whnf (← inferType f)).bindingDomain! (mkConst ``Nat)
  let program ← mkFreshExprMVar
    (← mkArrow (mkConst ``Value) (mkApp (mkConst ``Code) (mkConst ``Value)))
  mkAppM ``HasProgramInO #[f, program, ← mkFreshExprMVar growth, ← mkFreshExprMVar growth]

open Lean Meta in
/-- Close a program request. Growth placeholders take the produced growth; a stated growth
leaves the two `Dominated` comparisons for the same program. -/
def finishProgram (goal : MVarId) (result : Lean.Expr) : MetaM (List MVarId) :=
    goal.withContext do
  let target := (← whnfR (← instantiateMVars (← goal.getType))).consumeMData
  let actual := (← whnfR (← instantiateMVars (← inferType result))).consumeMData
  unless target.isAppOfArity ``HasProgramInO 8 && actual.isAppOfArity ``HasProgramInO 8 do
    throwError "source translation: expected a HasProgramInO goal, got {target} and {actual}"
  -- A named placeholder takes the produced program or growth, like an anonymous one; a hole is
  -- left to `fill_hole`, and takes only a program over the variables it lists.
  let placeholder? (e : Lean.Expr) : MetaM (Option MVarId) := do
    let .mvar id := e | return none
    return if (← id.isAssigned) || (← id.isReadOnly) then none else some id
  if let some id ← placeholder? target.getAppArgs[5]! then
    discard <| id.checkedAssign actual.getAppArgs[5]!
  let mut obligations := []
  let mut comparisons := #[]
  for i in [6, 7], tag in [`time, `peak] do
    let requested := target.getAppArgs[i]!
    -- Structural growth is shown with beta redexes and constructor projections reduced, and
    -- without encoding a tree again. A value that the translation of a `let` marks by
    -- `withProgram` is shown as itself, also in types and proofs.
    let growth ← deltaExpand actual.getAppArgs[i]! (· == ``withProgram)
    let produced := (← dsimp growth (← Simp.mkContext
      (config := { zeta := false, zetaDelta := false, iota := false })
      (simpTheorems := #[← ({} : SimpTheorems).addConst ``Tree.encode_self]))).1
    if let some id ← placeholder? requested then id.assign produced
    if ← withReducible (isDefEq requested produced) then
      comparisons := comparisons.push (← mkAppM ``Dominated.refl #[produced])
    else
      let h ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Dominated #[produced, requested])
        (tag := tag)
      comparisons := comparisons.push h
      obligations := obligations ++ [h.mvarId!]
  let value ← if obligations.isEmpty then pure result
    else mkAppM ``HasProgramInO.mono #[result, comparisons[0]!, comparisons[1]!]
  unless ← isDefEq (← goal.getType) (← inferType value) do
    -- A program left as a hole is filled only by `fill_hole`.
    if let .mvar hole := (target.getArg! 5).getAppFn then
      if (Hole.infoExt.getState (← getEnv)).contains hole && !(← hole.isAssigned) then
        let name := (← hole.getDecl).userName.eraseMacroScopes
        let others := (collectFVars {} (← instantiateMVars (actual.getArg! 5))).fvarIds.filter
          fun v => !(target.getArg! 5).getAppArgs.any (·.containsFVar v)
        unless (← hole.isReadOnly) || others.isEmpty do
          throwError "source translation: the program depends on \
            {.andList (others.toList.map (m!"`{Expr.fvar ·}`"))}, which the hole `{name}` does \
            not list"
        throwError "source translation: the program is the hole `{name}`; write \
          `fill_hole {name} in` before the tactic"
    throwError "source translation: the implementation does not match the requested source"
  goal.assign value
  return obligations

open Lean Meta Mathlib.Meta.FunProp in
private def sourceQuery (search : Lean.Expr → FunPropM (Option Result))
    (context : Mathlib.Meta.FunProp.Context) (target : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let env ← getEnv
  let state : Mathlib.Meta.FunProp.State :=
    { morTheorems := morTheoremsExt.getState env,
      transitionTheorems := transitionTheoremsExt.getState env }
  let (result, _) ← (search target context).run state
  return result.map (·.proof)

open Lean Meta in
/-- The bound `T` of a growth property `IsO(T)`, matched up to reducible definitions; a bound left
as a placeholder, as in `IsO(_)`, becomes a metavariable. -/
private def growthBound? (property : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if (← instantiateMVars property).isMVar then return none
  let growthType := (← whnf (← inferType property)).bindingDomain!
  let bound ← mkFreshExprMVar growthType
  let bigO ← withLocalDeclD `t growthType fun t => do
    mkLambdaFVars #[t] (← mkAppM ``Dominated #[t, bound])
  unless ← withReducible (isDefEq property bigO) do return none
  return some (← instantiateMVars bound)

open Lean Meta in
/-- The form the translation composes of an implementation `h`: itself, or for `HasProgramIn` the
same program, each growth being the stated `T` under `IsO(T)` and that of the chosen budgets under
another growth property. -/
private def composedProgram? (h : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let type := (← instantiateMVars (← inferType h)).consumeMData
  if type.isAppOfArity ``HasProgramInO 8 then return some h
  unless type.isAppOfArity ``HasProgramIn 8 do return none
  -- The arguments are read off the statement, so no instance is synthesized again.
  let levels := type.getAppFn.constLevels!
  let args := type.getAppArgs
  let ofImplementation (name : Name) := mkAppN (mkConst name levels) (args ++ #[h])
  match ← growthBound? args[6]!, ← growthBound? args[7]! with
  | some t, some p =>
    return some (mkAppN (mkConst ``HasProgramInO.mk levels) (args.extract 0 6 ++ #[t, p, h]))
  | none, none => return some (ofImplementation ``HasProgramIn.hasProgramInO)
  | time?, peak? =>
    -- The chosen growth is weakened to a stated one by its specification.
    let component (bound? : Option Lean.Expr) (chosen : Lean.Expr) (spec : Name) :
        MetaM (Lean.Expr × Lean.Expr) := do
      match bound? with
      | some bound => return (bound, ofImplementation spec)
      | none => return (chosen, ← mkAppM ``Dominated.refl #[chosen])
    let time := ofImplementation ``HasProgramIn.time
    let peak := ofImplementation ``HasProgramIn.peak
    let (t, ht) ← component time? time ``HasProgramIn.time_spec
    let (p, hp) ← component peak? peak ``HasProgramIn.peak_spec
    return some (mkAppN (mkConst ``HasProgramInO.mono levels) (args.extract 0 6 ++
      #[time, peak, ofImplementation ``HasProgramIn.hasProgramInO, t, p, ht, hp]))

open Lean Meta in
/-- `fun t h => proof h`, showing that every growth `t` dominated by `growth` has a property. -/
private def forallDominated (growth : Lean.Expr) (proof : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  withLocalDeclD `t (← inferType growth) fun t => do
    withLocalDeclD `h (← mkAppM ``Dominated #[t, growth]) fun h => do
      mkLambdaFVars #[t, h] (← proof h)

open Lean Meta in
/-- One growth property `T` of a `HasProgramIn` goal, read by its shape. Returns the growth `t`
asked of the implementation, the proof of `∀ t', Dominated t' t → T t'` that
`HasProgramInO.hasProgramIn_of_forall_dominated` takes, and the goals left:

* `IsO(B)`: `t` is `B` and the proof is `fun _ h => h`, so the translation compares its growth
  with `B`;
* `IsPoly s`: `t` is left to the translation and the proof is
  `fun _ h => IsPoly.of_dominated ?poly h`, where `?poly : IsPoly s t` is the goal left, tagged
  `tag`;
* `fun _ => True`: `t` is left to the translation and the proof is `fun _ _ => trivial`.

Reducible definitions are unfolded. A property left open is rejected: choosing one would decide
the statement for the user. The supported shapes are listed here by hand, which is the current
state, not a decision (W73). -/
private def growthComponent (growthType property : Lean.Expr) (tag : Name) :
    MetaM (Lean.Expr × Lean.Expr × List MVarId) := do
  if (← instantiateMVars property).isMVar then
    throwError "source translation: the {tag} growth property is left open; write `IsO(_)` to \
      have the translated growth filled in"
  if let some bound ← growthBound? property then
    return (bound, ← forallDominated bound pure, [])
  let growth ← mkFreshExprMVar growthType
  let shape := (← whnfR property).consumeMData.eta
  if shape.isAppOfArity ``IsPoly 2 then
    let poly ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``IsPoly #[shape.appArg!, growth]) tag
    return (growth, ← forallDominated growth (mkAppM ``IsPoly.of_dominated #[poly, ·]),
      [poly.mvarId!])
  if let .lam _ _ (.const ``True _) _ := shape then
    return (growth, ← forallDominated growth fun _ => pure (mkConst ``True.intro), [])
  throwError "source translation: unsupported {tag} growth property `{property}`; expected \
    `IsO(T)`, `IsPoly s` or `fun _ => True`, also through reducible definitions"

open Lean Meta in
/-- Reduce a `HasProgramIn` goal to the form the translation composes: the goal is assigned
`HasProgramInO.hasProgramIn_of_forall_dominated ?implementation ht hp`, where `growthComponent`
gives, for the time and for the peak property, the growth asked of `?implementation` and the
proofs `ht`, `hp`. The term is assembled here and not by `refine`: the program of the goal may be
a hole being filled, which `refine` rejects, and the goals left carry the tags `time` and `peak`.
Returns the implementation goal followed by the polynomial goals. -/
private def programInGoals (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  -- The arguments are read off the statement, as in `composedProgram?`.
  let levels := target.getAppFn.constLevels!
  let args := target.getAppArgs
  let growthType ← mkArrow args[0]! (mkConst ``Nat)
  let (t, ht, timeGoals) ← growthComponent growthType args[6]! `time
  let (p, hp, peakGoals) ← growthComponent growthType args[7]! `peak
  let implementation ← mkFreshExprSyntheticOpaqueMVar
    (mkAppN (mkConst ``HasProgramInO levels) (args.extract 0 6 ++ #[t, p])) `implementation
  goal.assign (mkAppN (mkConst ``HasProgramInO.hasProgramIn_of_forall_dominated levels)
    (args.extract 0 6 ++ #[t, p, args[6]!, args[7]!, implementation, ht, hp]))
  return implementation.mvarId! :: timeGoals ++ peakGoals

open Lean Meta Mathlib.Meta.FunProp in
private def localSourceCertificate (goal : Lean.Expr) : FunPropM (Option Result) := do
  unless goal.isAppOfArity ``HasProgramInO 8 do return none
  if goal.getAppArgs[4]!.hasExprMVar then return none
  let locals := (← getLCtx).foldl (fun ds d => d :: ds) []
  for decl in locals do
    if decl.kind == .auxDecl then continue
    let type ← instantiateMVars decl.type
    unless type.isAppOfArity ``HasProgramInO 8 do continue
    if let some result ← Search.attempt do
        if ← withReducible (isDefEq type goal) then return some ⟨decl.toExpr⟩
        return none then
      return some result
  return none
open Lean Meta in
private def typedSourceImplementation (target implementation : Lean.Expr) : MetaM Lean.Expr := do
  unless target.isAppOfArity ``HasProgramInO 8 do return implementation
  let actual ← inferType implementation
  if ← withReducible (isDefEq actual target) then return implementation
  unless ← withDefault (isDefEq actual target) do
    throwError "source translation: the implementation has a different source type or encoding"
  let source := actual.getAppArgs[4]!
  let desired := (← instantiateMVars target).getAppArgs[4]!
  let equality ← typedSourceProof (← mkEq source desired) (← mkEqRefl source)
  mkAppM ``HasProgramInO.congr #[implementation, equality]

open Lean in
/-- Program and growth arguments are results of a query, so they do not distinguish cached
requests. -/
private def implementationKey (goal : Lean.Expr) : Lean.Expr :=
  if goal.isAppOfArity ``HasProgramInO 8 then mkAppN goal.getAppFn (goal.getAppArgs.extract 0 5)
  else goal

open Lean Meta Mathlib.Meta.FunProp in
/-- A constructor applied to computed fields, through its structural encoding: the fields are
computed in turn and paired, after a constant tag if the encoding starts with one. The growth
counts each field and the result once, so the encoding's tuple does not appear in it. -/
private def constructorRule (search : Lean.Expr → FunPropM (Option Result)) (goal : Lean.Expr) :
    FunPropM (Option Result) :=
  lambdaTelescope (goal.getArg! 4) fun xs body => do
    let #[x] := xs | return none
    -- A reducible definition whose value is a constructor application is unfolded once to expose
    -- it; nothing else is computed. Whether a request still arrives here with such a head, the
    -- normal form having unfolded reducible heads already, is not established (plan W70).
    let body ← if ← isConstructorApp body then pure body else do
      let some value ← withReducible <| unfoldDefinition? body | return none
      let value := value.headBeta
      unless (← isConstructorApp value) && (← constructorEncoding value).isSome do return none
      pure value
    let encodeTree (e : Lean.Expr) := mkAppM ``encode #[mkConst ``Tree, e]
    let encodeAs (type e : Lean.Expr) := do
      mkAppOptM ``encode #[mkConst ``Tree, type,
        ← synthInstance (← mkAppM ``UniqueEncoding #[mkConst ``Tree, type]), e]
    -- The value is encoded at the requested type.
    let code ← mkAppOptM ``encode
      #[mkConst ``Tree, (goal.getArg! 1).beta #[x], (goal.getArg! 3).beta #[x], body]
    let some (proof, components) ← constructorEncoding body | return none
    let (tag, fields) ← match components with
      | (first, type) :: rest@(_ :: _) =>
        -- A closed tag is written as its code, without computing it.
        if first.hasFVar || first.hasMVar then pure (none, components)
        else pure (some (first, ← encodeAs type first), rest)
      | _ => pure (none, components)
    if fields.isEmpty then return none
    let growth ← mkArrow (← inferType x) (mkConst ``Nat)
    let mut proofs := #[]
    for (field, type) in fields do
      -- A field is computed at its declared type, whose encoding is found by that name.
      let inst ← synthInstance (← mkAppM ``UniqueEncoding #[mkConst ``Tree, type])
      let fieldGoal ← mkAppOptM ``HasProgramInO #[none, ← mkLambdaFVars #[x] type, none,
        ← mkLambdaFVars #[x] inst, ← mkLambdaFVars #[x] field,
        ← mkFreshExprMVar (← mkArrow (mkConst ``Value) (mkApp (mkConst ``Code) (mkConst ``Value))),
        ← mkFreshExprMVar growth, ← mkFreshExprMVar growth]
      let some r ← search fieldGoal | return none
      proofs := proofs.push r.proof
    let mut chain ← mkAppM ``HasProgramInO.with_size #[proofs.back!]
    for h in proofs.pop.reverse do
      chain ← mkAppM ``HasProgramInO.field_cons #[h, chain]
    let some (first, T) := tag |
      return some ⟨← mkAppM ``HasProgramInO.of_fields #[← mkLambdaFVars #[x] proof, chain]⟩
    let tuple := ((← inferType chain).getArg! 4).beta #[x]
    let tagged ← mkEq code (mkApp2 (mkConst ``Tree.pair) T (← encodeTree tuple))
    let henc ← mkExpectedTypeHint
      (← mkEqTrans proof (← mkAppM ``encode_prod #[first, tuple])) tagged
    return some ⟨← mkAppM ``HasProgramInO.of_tagged_fields #[T, ← mkLambdaFVars #[x] henc, chain]⟩

open Lean Meta Mathlib.Meta.FunProp in
/-- For a value `b` of a type with a `source_view` view `⌜y⌝ₜ = ⌜g y⌝ₜ`, such as an index, a
subtype or a `FinVector`, the request for the value computed instead and the equation of their
codes, which have the same program and growth. The view `g y` of a value `y` is computed as `y`.
Otherwise `b` is computed as `w` by a `source_view` equation `⌜b⌝ₜ = ⌜w⌝ₜ`, or through its view
`g b`: as the form of `g b` given by a `source_view` equation, or as `g b` itself when `g` has
rules. A projection of the input is stored, left to field extraction. An equation whose left side
applies a variable is not used. -/
private def viewRequest? (goal : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) :=
  lambdaBoundedTelescope (goal.getArg! 4) 1 fun xs body => do
    let #[x] := xs | return none
    let some ext ← getSimpExtension? `source_view | return none
    let thms ← ext.getTheorems
    let code ← mkAppOptM ``encode
      #[mkConst ``Tree, (goal.getArg! 1).beta #[x], (goal.getArg! 3).beta #[x], body]
    -- The equation `code = ⌜v⌝ₜ` for the value `v` computed instead.
    let field : MetaM (Option Lean.Expr) := do
      let .app _ y := body | return none
      -- A proof or a type has no code.
      let some y ← (observing? (mkAppM ``encode #[mkConst ``Tree, y]) : MetaM _) | return none
      rootEquation thms y true fun r h => do
        unless ← withReducible (isDefEq r.appArg! body) do return none
        return some (← mkExpectedTypeHint (← mkEqSymm h) (← mkEq code y))
    let form : MetaM (Option Lean.Expr) := do
      if Search.isProjectionOf (← getEnv) x body then return none
      rootEquation thms code true fun r h => do
        let w := r.appArg!
        unless w.isApp && w.appArg! == body do return some h
        if let some h' ← rootEquation thms w false fun _ h' => return some h' then
          return some (← mkEqTrans h (← mkCongrArg r.appFn! h'))
        let some name := w.getAppFn.constName? | return none
        -- The field of a constructor; its equations have no key, being reduced in the index.
        if let some info ← getProjectionFnInfo? name then
          if let some value ← projectCore? body info.i then
            return some (← mkExpectedTypeHint h (← mkEq code (mkApp r.appFn! value)))
        if (← getTheoremsForFunction name ``HasProgramInO).isEmpty then return none
        return some h
    let some h ← do if let some h ← field then pure (some h) else form | return none
    let some (_, _, value) := (← inferType h).eq? | return none
    let next ← mkAppOptM ``HasProgramInO #[none, ← mkLambdaFVars #[x] (value.getArg! 1), none,
      ← mkLambdaFVars #[x] (value.getArg! 2), ← mkLambdaFVars #[x] value.appArg!,
      goal.getArg! 5, goal.getArg! 6, goal.getArg! 7]
    return some (next, ← mkLambdaFVars #[x] h)

open Lean Meta Mathlib.Meta.FunProp in
/-- A value with a view is computed through it (`viewRequest?`), with the same program and growth:
the request `viewRequest?` gives is searched, and its result transported along the equation. -/
private def viewRule (search : Lean.Expr → FunPropM (Option Result)) (goal : Lean.Expr) :
    FunPropM (Option Result) := do
  let some (next, h) ← viewRequest? goal | return none
  let some r ← search next | return none
  return some ⟨← mkAppM ``HasProgramInO.of_encode #[h, r.proof]⟩

open Lean Meta in
/-- The value of codes corresponding to `e`, where `pattern` is the argument type of a fact: the
entries at a type parameter of the fact become their codes, through lists, optional values and
pairs. The value and the equation that its code is that of `e`.

Provisional per-container bridge: polymorphic `HasProgramIn` theorems quantify their hidden `IsO`
constants inside the type parameter (`∀ β, ∃ C`), so dependent calls currently map containers to
fixed `Tree`-valued containers to obtain a uniform constant. Revisit and remove special-case
container handling once a general uniform-constant mechanism is chosen. -/
private partial def codesView (pattern e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let pattern ← instantiateMVars pattern
  if pattern.isMVar then
    let code ← mkAppM ``encode #[mkConst ``Tree, e]
    return some (code, ← mkAppM ``Tree.encode_self #[code])
  if !pattern.hasMVar then
    return some (e, ← mkEqRefl (← mkAppM ``encode #[mkConst ``Tree, e]))
  -- A fact matched by its head may be about another type with the same notation.
  let type ← whnfR (← inferType e)
  -- Lists and optional values map their entries to codes.
  for (container, map, congr) in [(``List, ``List.map, ``encode_list_map_of_encode),
      (``Option, ``Option.map, ``encode_option_map_of_encode)] do
    if pattern.isAppOfArity container 1 then
      unless type.isAppOfArity container 1 do return none
      let some (view, equation) ← withLocalDeclD `a type.appArg! fun a => do
          let some (v, h) ← codesView pattern.appArg! a | return none
          return some ((← mkLambdaFVars #[a] v).eta, ← mkLambdaFVars #[a] h) | return none
      return some (← mkAppM map #[view, e], ← mkAppM congr #[view, equation, e])
  if pattern.isAppOfArity ``Prod 2 then
    unless type.isAppOfArity ``Prod 2 do return none
    let some (v₁, h₁) ← codesView pattern.appFn!.appArg! (← mkAppM ``Prod.fst #[e]) | return none
    let some (v₂, h₂) ← codesView pattern.appArg! (← mkAppM ``Prod.snd #[e]) | return none
    let v ← mkAppM ``Prod.mk #[v₁, v₂]
    -- Stated on `e` itself rather than on the pair of its fields.
    let h ← mkExpectedTypeHint (← mkAppM ``encode_prod_congr #[h₁, h₂])
      (← mkEq (← mkAppM ``encode #[mkConst ``Tree, v]) (← mkAppM ``encode #[mkConst ``Tree, e]))
    return some (v, h)
  return none

open Lean Meta in
/-- A registered `HasProgramInO` fact instantiated where its function applied to `argument` is
`value`, compared as a selected implementation is (`Search.matchRegistered`), or at `Tree` for every
type parameter. -/
private def instantiateFact (fact : Name) (at? : Option (Lean.Expr × Lean.Expr)) :
    MetaM Lean.Expr := do
  let proof ← mkConstWithFreshMVarLevels fact
  let (args, binders, statement) ← forallMetaTelescopeReducing (← inferType proof)
  match at? with
  | some (argument, value) =>
    unless ← Search.matchRegistered ((statement.getArg! 4).beta #[argument]) value do
      throwError "{fact} does not apply"
  | none =>
    for arg in args do
      if (← whnf (← inferType arg)).isSort then
        unless ← isDefEq arg (mkConst ``Tree) do throwError "{fact} has no instance at codes"
  for arg in args, binder in binders do
    if binder.isInstImplicit && !(← arg.mvarId!.isAssigned) then
      arg.mvarId!.assign (← synthInstance (← inferType arg))
  instantiateMVars (mkAppN proof args)

open Lean Meta Mathlib.Meta.FunProp in
/-- A fact in simple form without premises, one program at every type, applied in `body` to
arguments whose types depend on the input `x`: the tuple of the arguments, its view of codes and
their equation, and the fact at codes and at the arguments. One whose program depends on its
parameters, such as a number, is rejected by `reject`; one needing an instance that the codes do not
have, such as `FinEnum Tree`, is passed over, the call's diagnostic naming the index. -/
private def codesInstance (reject : MessageData → MetaM Unit) (x body : Lean.Expr)
    (fact : FunctionTheorem) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let .decl name := fact.thmOrigin | return none
  unless fact.form == .uncurried && body.getAppNumArgs == fact.appliedArgs do return none
  if ← forallTelescope (← getConstInfo name).type fun ys _ => ys.anyM fun y => do
      return !(← y.fvarId!.getBinderInfo).isInstImplicit && (← isProp (← inferType y)) then
    return none
  let arguments := fact.mainArgs.map body.getArg!
  unless ← arguments.anyM fun a => return (← inferType a).containsFVar x.fvarId! do return none
  let argument ← arguments.pop.foldrM (fun a z => mkAppM ``Prod.mk #[a, z]) arguments.back!
  let (_, _, statement) ← forallMetaTelescopeReducing
    (← inferType (← mkConstWithFreshMVarLevels name))
  let some (view, equation) ← withLocalDeclD `z (← inferType argument) fun z => do
      let some (v, h) ← codesView (statement.getArg! 0) z | return none
      return some (← mkLambdaFVars #[z] v, ← mkLambdaFVars #[z] h) | return none
  let some atType ← observing? (instantiateFact name (some (argument, body))) | return none
  let some atCodes ← observing? (instantiateFact name none) | return none
  let program (h : Lean.Expr) := return (← instantiateMVars (← inferType h)).getArg! 5
  -- Compared as `mkAppM` compares the arguments of `comp_codes`.
  unless ← withNewMCtxDepth <| withAtLeastTransparency .default <|
      isDefEq (← program atCodes) (← program atType) do
    reject m!"source translation: `{body.getAppFn}` needs a selected implementation with one \
      program at every type: the type of its argument depends on the input here, and the program \
      of the one selected depends on its parameters (register one with them in its input with \
      `[program]`)"
    return none
  return some (argument, view, equation, atCodes, atType)

open Lean Meta Mathlib.Meta.FunProp in
/-- A function with one program at every type applied to arguments whose types depend on the
input: the tuple of the arguments is computed and the program runs on its code
(`HasProgramInO.comp_codes`). The growth is stated on the arguments, not on their codes. -/
private def codesComposition (reject : MessageData → MetaM Unit)
    (search : Lean.Expr → FunPropM (Option Result)) (goal : Lean.Expr) :
    FunPropM (Option Result) := do
  let some (argument, view, equation, atCodes, atTypes, viewed) ←
      lambdaTelescope (← etaExpand (goal.getArg! 4)) fun xs body => do
        let #[x] := xs | return none
        let body := body.headBeta
        -- A projection of the input is a subtree of its code, read by the structural stage.
        if Search.isProjectionOf (← getEnv) x body then return none
        let some name := body.getAppFn.constName? | return none
        for fact in ← getTheoremsForFunction name ``HasProgramInO do
          let some (argument, view, equation, atCodes, atType) ← codesInstance reject x body fact |
            continue
          return some (← mkLambdaFVars xs argument, ← mkLambdaFVars xs view,
            ← mkLambdaFVars xs equation, atCodes, ← mkLambdaFVars xs atType,
            ← mkLambdaFVars xs (equation.beta #[argument]))
        return none
    | return none
  let some hx ← search (← programGoal argument) | return none
  let result ← mkAppM ``HasProgramInO.comp_codes #[hx.proof, view, equation, atCodes, atTypes]
  let type ← whnfR (← inferType result)
  -- The growth at the codes is restated on the arguments.
  let lemmas ← [``encode_list_codes, ``List.length_map, ``Tree.encode_self].foldlM
    (·.addConst ·) ({} : SimpTheorems)
  let codes ← Simp.mkContext (simpTheorems := #[← lemmas.add (.other `codes) #[] viewed])
  let comparisons ← [6, 7].mapM fun i => do
    let growth := type.getArg! i
    match (← simp growth codes).1.proof? with
    | some equation => mkAppM ``dominated_of_eq #[equation]
    | none => mkAppM ``Dominated.refl #[growth]
  return some ⟨← mkAppM ``HasProgramInO.mono #[result, comparisons[0]!, comparisons[1]!]⟩

open Lean Meta Mathlib.Meta.FunProp in
/-- Whether a call passes a value whose type depends on the input, as the list in `lenOf x.2` at
`x : Σ n, List (Fin n)`. Instances, proofs and functions do not count: the instance of
`decide (x.1 < x.2)` and the branches of a dependent `if` mention the input in their types
without a value of an indexed type being passed. -/
private def passesIndexedValue (d : FunctionData) : MetaM Bool := do
  let info ← getFunInfoNArgs d.fn d.args.size
  (d.args.zip info.paramInfo).anyM fun (arg, param) => do
    let type ← whnfR (← inferType arg.expr)
    return param.isExplicit && type.containsFVar d.mainVar.fvarId! && !type.isForall &&
      !(← isProp type)

open Lean in
/-- For a request `HasProgramInO (fun x => withProgram (a x) (y x) (h x)) …`, the request for `y`,
which computes the marked value, and the equations `h` (`HasProgramInO.withProgram`). -/
private def markedRequest? (goal : Lean.Expr) : Option (Lean.Expr × Lean.Expr) := do
  guard (goal.isAppOfArity ``HasProgramInO 8)
  let .lam name type body bi := goal.getArg! 4 | none
  guard (body.isAppOfArity ``withProgram 4)
  return (goal.setArg 4 (.lam name type (body.getArg! 2) bi), .lam name type (body.getArg! 3) bi)

open Lean Meta Mathlib.Meta.FunProp in
/-- The diagnostic for a call `d` of a definition `name` that the search meets without a selected
implementation that applies. A class method is named with the type of its instance where that
type mentions no local variable, as `` `BEq.beq` at `BEq (Fin 3)` ``; otherwise it would show the
search's own names for the input. Where the call passes a value whose type depends on the input,
an implementation selected at each fixed index does not apply, and the message says which kind is
needed. The hint names what the user can list instead: the definition to unfold it, or for a
class method the method, unfolded at every instance, or an equation for it; only an equation where
the definition is `listed` already and did not unfold here, as a class method does not where its
instance is a variable. Where `d` reads a field of a structure that `name` gives
(`reportedDefinition?`), the message names the field `read?` instead, and the hint the definition
`name` to unfold, or an equation for the field where `name` is recursive. -/
private def selectionMessage (d : FunctionData) (name : Lean.Name) (listed : Bool)
    (read? : Option Lean.Expr) : MetaM Lean.MessageData := do
  let mut subject := m!"`{.ofConstName name}`"
  let mut atType := m!""
  let mut hint := m!"unfold it with `source_fun_prop [{.ofConstName name}]`"
  if let some read := read? then
    subject := m!"`{toString (← ppExpr read)}`"
    -- A recursive definition is not unfolded even when listed, so listing it here never helps.
    hint := if ← isRecursiveDefinition name then
        m!"list an equation for it in `source_fun_prop [...]`"
      else m!"unfold `{.ofConstName name}` with `source_fun_prop [{.ofConstName name}]`"
  else if let some info ← classMethodInfo? name then
    hint := m!"list `{.ofConstName name}` or an equation for it in `source_fun_prop [...]`"
    if h : info.numParams < d.args.size then
      let type ← instantiateMVars (← inferType d.args[info.numParams].expr)
      unless type.hasFVar || type.hasMVar do atType := m!" at `{toString (← ppExpr type)}`"
  if listed then
    hint := m!"list an equation for it in `source_fun_prop [...]`: `{.ofConstName name}` is \
      listed, but does not unfold here"
  let kind := if ← passesIndexedValue d then " with the index in its input: the type of its \
    argument depends on the input here, and an implementation at each fixed index does not apply"
    else ""
  return m!"source translation: {subject}{atType} needs a selected implementation\
    {kind} (register one with `[program]`, or {hint})"

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
private partial def sourceSearch (session : Search.Session)
    (ancestors : Array Lean.Expr) (goal : Lean.Expr) : FunPropM (Option Result) := do
  let goal ← instantiateMVars goal
  trace[source.translation] "implementation query: {goal}"
  session.step
  trace[Meta.Tactic.fun_prop] "source step {← session.steps.get}: {goal}"
  if let some result ← localSourceCertificate goal then return some result
  let key := implementationKey goal
  if let some { proof? := some proof, .. } := (← get).cache.find? key then
    if ← isDefEq goal (← inferType proof) then return some ⟨proof⟩
  -- Auxiliary theorems of a failed attempt are rolled back; results using them are recomputed.
  if let some proof := (← session.results.get)[key]? then
    if proof.getUsedConstants.all (← getEnv).contains then
      if ← isDefEq goal (← inferType proof) then return some ⟨proof⟩
  -- Only requests with unconstrained growth are failures of the source function itself.
  let unconstrained := !goal.isAppOfArity ``HasProgramInO 8 ||
    (goal.getAppArgs[6]!.isMVar && goal.getAppArgs[7]!.isMVar)
  if unconstrained && (← get).failureCache.contains key then return none
  if ancestors.contains key then return none
  let ancestors := ancestors.push key
  increaseSteps
  let restore ← Search.checkpoint
  let search := sourceSearch session ancestors
  let context ← read
  -- A branch has a different local context: only fuel, path and diagnostics cross this boundary.
  let query := sourceQuery search context
  let finish (result : Option Result) : FunPropM (Option Result) := do
    if let some r := result then
      let proof ← instantiateMVars
        (← typedSourceImplementation (← instantiateMVars goal) (← instantiateMVars r.proof))
      unless key.hasFVar || key.hasMVar || proof.hasFVar || proof.hasMVar do
        session.results.modify (·.insert key proof)
      return some (← cacheResult key { r with proof })
    restore
    if unconstrained then cacheFailure key
    return none
  match goal with
  | .forallE .. =>
    return ← finish (← forallTelescope goal fun xs body => do
      let some proof ← query body | return none
      return some ⟨← mkLambdaFVars xs proof⟩)
  | .letE .. =>
    return ← finish (← letTelescope goal fun xs body => do
      let some proof ← query body | return none
      return some ⟨← mkLambdaFVars (generalizeNondepLet := false) xs proof⟩)
  | _ => pure ()
  let some (decl, f) ← getFunProp? goal | return ← finish none
  -- Certify a specified source; a speculative rule must not invent missing callbacks.
  if f.hasExprMVar then return ← finish none
  -- A value marked by `withProgram` is computed as the expression given for it, before any rule
  -- unfolds or normalizes the marker.
  let computeMarked (request h : Lean.Expr) : FunPropM (Option Result) := Search.attempt do
    let some r ← search request | return none
    return some ⟨← mkAppM ``HasProgramInO.withProgram #[h, r.proof]⟩
  if let some (request, h) := markedRequest? goal then return ← finish (← computeMarked request h)
  -- A field of a field of the input is a subtree of its code; a closed value, or one over the
  -- request's parameters, is a constant.
  if goal.isAppOfArity ``HasProgramInO 8 then
    if let some r ← Search.attempt (fieldRule goal) then return ← finish (some r)
    if let some r ← Search.attempt (closedRule session goal) then return ← finish (some r)
  -- Encoding an unsupported source call is not an instruction to translate its encoder.
  let encodedCall ← lambdaTelescope f fun _ body => do
    unless body.isAppOfArity ``UniqueEncoding.encode 4 do return none
    let some name := body.appArg!.getAppFn.constName? | return none
    return if ← isRecursiveDefinition name then some name else none
  -- Rules recursively use this driver, including callbacks; no preliminary scan is needed. A
  -- projection is reduced only where its structure reduces to a constructor application without
  -- unfolding a definition or an instance (`dataProjectionStructure?`).
  let data ← withConfig (fun c => { c with proj := .yes }) <| getFunctionData? f defaultUnfoldPred
  let result ← match data with
    | .lam f => Search.lambdaRules search decl .pi (goal.setArg decl.funArgId f)
    | .letE f => Search.letRule search decl (goal.setArg decl.funArgId f) f
    | .data d => withLCtx d.lctx d.insts do
      let target := goal.setArg decl.funArgId (← d.toExpr)
      -- The normal form may bring a marker to the head: `(withProgram …, y).1` has one.
      if let some (request, h) := markedRequest? target then return ← computeMarked request h
      if d.isIdentityFun then return ← Search.lambdaRules search decl .id target
      if d.isConstantFun then
        if let some r ← Search.lambdaRules search decl .const target then return some r
      -- What the user lists for the request comes before the selected implementations: a listed
      -- equation whose left side is the call replaces it by its right side; a listed definition is
      -- unfolded.
      if goal.isAppOfArity ``HasProgramInO 8 then
        if let some (f, h) ← rewriteListed? session d then
          -- An equation whose right side leads back to its left side is applied without end. The
          -- recursion depth bounds this, as it bounds `simp` with such an equation. Where the
          -- search returns to a source under way, nothing more specific is recorded, and the
          -- failure names the right side; the report adds the path below the request.
          let some r ← mapMetaM withIncRecDepth (search (target.setArg decl.funArgId f)) |
            session.reject ancestors m!"source translation: no implementation for the right side \
              of a listed equation, `{f}`"
            return none
          return some ⟨← mkAppM ``HasProgramInO.congr #[r.proof, h]⟩
      if let some f ← unfoldListed? session d then
        return ← search (target.setArg decl.funArgId f)
      let candidates ← Search.functionTheorems decl d
      let env ← getEnv
      -- This driver owns every stage; queries and certificate adapters do not schedule work.
      let info? ← match d.fn with
        | .const name _ => pure (some (← getConstInfo name))
        | _ => pure none
      -- A constructor of values at hand, such as a pair, is assembled from subtrees of the input's
      -- code; a constructor has no implementation to select.
      if info?.any (·.isCtor) then
        if let some r ← Search.attempt
            (assembleRule session goal (target.getArg! decl.funArgId)) then
          return some r
      if let some r ← Search.functionRules search decl target d candidates then return some r
      -- A `match` on a part of the input is eliminated by its type's elimination rule. One on a
      -- computed value names the value by a `let` first, after which it is a part of the input.
      -- No other rule applies to data: they would pass the branches as closures, which have no
      -- encoding.
      if let .const name _ := d.fn then
        if (← getMatcherInfo? name).isSome || isCasesOnLike env name || isRecCore env name then
          if let some r ← Search.attempt (casesRule search target) then return some r
          let source := target.getArg! decl.funArgId
          if ← eliminatesData source then
            if let some f ← letEliminated? source then
              return ← search (target.setArg decl.funArgId f)
            if let some message ← casesMessage? source then session.reject ancestors message
            return none
      -- A function with one program at every type, at an argument whose type depends on the input.
      if let .const name _ := d.fn then
        unless (← getTheoremsForFunction name ``HasProgramInO).isEmpty do
          if let some r ← Search.attempt
              (codesComposition (session.reject ancestors) search target) then
            return some r
      -- A value with a view is computed through it.
      if let some r ← Search.attempt (viewRule search target) then return some r
      if let some name := encodedCall then
        session.reject ancestors (Search.recursionMessage name)
        return none
      -- So is a reducible definition whose value is such a constructor, after its selected
      -- implementations; otherwise a constructor is built from its fields, also as the value of a
      -- reducible definition.
      if info?.any fun info => info.isCtor || info.isDefinition then
        if info?.any (·.isDefinition) then
          if let some r ← Search.attempt
              (assembleRule session goal (target.getArg! decl.funArgId)) then
            return some r
        if let some r ← Search.attempt (constructorRule search target) then return some r
      -- An encoder describes representation; unfolding it does not select an algorithm.
      if d.fn.isConstOf ``UniqueEncoding.encode then
        session.reject ancestors m!"source translation: no implementation for the encoded result; \
          register one with `[program]`"
        return none
      let decomposition ← d.decomposition
      let dependent : MetaM Bool := d.args.anyM fun arg => do
        return (← inferType arg.expr).containsFVar d.mainVar.fvarId!
      if let .failed := decomposition then
        if ← dependent then
          if let some r ← Search.attempt do
              let some (outer, inner) ← Environment.decomposition? (← d.toExpr) | return none
              Search.lambdaRules search decl .comp target (some (outer, inner)) then
            return some r
      if let some f ← d.unfoldHeadFVar? then
        return ← sourceSearch session ancestors (target.setArg decl.funArgId f)
      -- A local function is implemented only by a local certificate.
      if d.fn.isFVar && d.fn != d.mainVar then
        session.reject ancestors m!"source translation: `{d.fn}` needs an implementation (a \
          `HasProgramIn` hypothesis)"
        return none
      if let .const name _ := d.fn then
        if ← isRecursiveDefinition name then
          session.reject ancestors (Search.recursionMessage name)
          return none
        unless (← getMatcherInfo? name).isSome do
          if let some f ← unfoldReducible? d then
            return ← search (target.setArg decl.funArgId f)
          if let some (name, read?) ← reportedDefinition? d then
            session.reject ancestors
              (← selectionMessage d name (session.definitions.contains name) read?)
            return none
      if let .comp outer inner := decomposition then
        if let some r ← Search.lambdaRules search decl .comp target
            (some (outer, inner)) then
          return some r
      return none
  finish result

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
private def sourceContext : MetaM Mathlib.Meta.FunProp.Context := do
  let tactic ← `(tactic| first | with_reducible assumption | infer_param)
  let config := { maxSteps := source.maxSteps.get (← getOptions) : Mathlib.Meta.FunProp.Config }
  return { disch := tacticToDischarge tactic, config }

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
/-- Certify a callback named in a method syntax completely, sharing the method's session and so
what the user lists for the request. -/
def certifyCallback (session : Search.Session) (method name : Name) (callback : Lean.Expr) :
    TacticM Lean.Expr := do
  if callback.hasExprMVar then
    throwError "source {method}: provide a concrete `{name}` callback"
  session.failure.set none
  let some proof ← sourceQuery (sourceSearch session #[]) (← sourceContext)
      (← programGoal callback) |
    try session.report catch ex => throwError "source {method} `{name}`: {ex.toMessageData}"
  let proof ← instantiateMVars proof
  if proof.hasExprMVar || proof.hasSorry then
    throwError "source {method}: the `{name}` callback has unfinished obligations"
  trace[source.translation] "source {method}: translating {name} complete"
  return proof

open Lean Elab Tactic in
/-- Elaborate a user-supplied source term. Its errors are reported, never replaced by `sorry`. -/
def elabSourceTerm (stx : Syntax) (type : Lean.Expr) : TacticM Lean.Expr :=
  Term.withoutErrToSorry <| elabTermEnsuringType stx type

open Lean Meta Elab Tactic in
/-- Translate with each local `HasProgramIn` hypothesis also given in the form the translation
composes, as by `program`; the copies are cleared from the goals left. -/
def withComposedLocals (translate : TacticM (List MVarId)) : TacticM (List MVarId) := do
  let goal ← getMainGoal
  let copies ← goal.withContext do
    (← getLCtx).foldlM (init := #[]) fun copies decl => do
      if decl.isImplementationDetail then return copies
      unless (← instantiateMVars decl.type).consumeMData.isAppOfArity ``HasProgramIn 8 do
        return copies
      let some value ← composedProgram? decl.toExpr | return copies
      return copies.push
        { userName := ← mkFreshUserName decl.userName, type := ← inferType value, value }
  if copies.isEmpty then return ← translate
  let (fvars, goal) ← goal.assertHypotheses copies
  replaceMainGoal [goal]
  (← translate).mapM fun g => fvars.foldrM (fun f g => g.tryClear f) g

open Lean in
/-- What an entry listed for a request is (`withListed`). -/
private inductive Listed where
  /-- A definition to unfold where it is called. -/
  | definition (name : Name)
  /-- An implementation, in the form the translation composes. -/
  | implementation (value : Lean.Expr)
  /-- A proof of `∀ xs, lhs = rhs`, used from left to right, with the universe parameters it is
  stated in. -/
  | equation (proof : Lean.Expr) (params : List Name)

open Lean Meta in
/-- What a listed proof `proof`, written `term` and stated in the universe parameters `params`, is
by its statement: an implementation, or an equation, read from right to left with `reverse`
(`withListed`). -/
private def listedProof (term : Lean.Syntax) (reverse : Bool) (proof : Lean.Expr)
    (params : List Name) : MetaM Listed := do
  if ← forallTelescope (← inferType proof) fun _ body =>
      return body.isAppOf ``HasProgramIn || body.isAppOf ``HasProgramInO then
    if reverse then throwError "source translation: `←` applies to an equation, not to `{term}`"
    let proof := proof.instantiateLevelParams params (← params.mapM fun _ => mkFreshLevelMVar)
    return .implementation (← forallTelescope (← inferType proof) fun xs _ => do
      let some h ← composedProgram? (mkAppN proof xs) |
        throwError "source translation: `{term}` is not an implementation"
      mkLambdaFVars xs h)
  let proof ← forallTelescope (← inferType proof) fun xs body => do
    unless body.isAppOfArity ``Eq 3 do throwError "source translation: `{term}` is neither a \
      definition, an implementation nor an equation"
    if reverse then mkLambdaFVars xs (← mkEqSymm (mkAppN proof xs)) else pure proof
  return .equation proof params

open Lean Meta Elab in
/-- Read an entry `[←] t` of `source_fun_prop [...]` by what `t` is (`withListed`): a definition,
named or given by notation, or a proof. -/
private def elabListed (entry : Lean.Syntax) : TermElabM Listed := withRef entry do
  unless (entry.getArg 0).isNone do
    throwError "source translation: `↓` and `↑` do not apply to a listed entry"
  let reverse := !(entry.getArg 1).isNone
  let term := entry.getArg 2
  match ← Term.resolveId? term (withInfo := true) <|> Term.elabCDotFunctionAlias? ⟨term⟩ with
  | some (.const name _) =>
    let info ← getConstInfo name
    if ← isProp info.type then
      return ← listedProof term reverse (mkConst name (info.levelParams.map mkLevelParam))
        info.levelParams
    if reverse then throwError "source translation: `←` applies to an equation, not to `{name}`"
    unless info.isDefinition do
      throwError "source translation: `{name}` is neither a definition nor a proof"
    return .definition name
  | some e => listedProof term reverse e []
  | none =>
    let e ← Term.withoutErrToSorry <| Term.elabTerm term none
    Term.synthesizeSyntheticMVarsNoPostponing
    let r ← abstractMVars (← instantiateMVars e)
    listedProof term reverse r.expr r.paramNames.toList

open Lean Meta in
/-- The session of a request listing `listed`, and the implementations among them with their
positions, to be added as local hypotheses (`withListed`). -/
private def listedSession (listed : Array Listed) :
    MetaM (Search.Session × Array (Hypothesis × Nat)) := do
  let mut definitions := {}
  let mut equations := {}
  let mut hypotheses := #[]
  for (entry, i) in listed.zipIdx do
    match entry with
    | .definition name =>
      -- Of a definition listed twice, the later entry is the one not used.
      unless definitions.contains name do definitions := definitions.insert name i
    | .equation proof params =>
      let keys ← withNewMCtxDepth do
        let (_, _, type) ← forallMetaTelescope (← inferType proof)
        DiscrTree.mkPath type.appFn!.appArg!
      equations := equations.insertKeyValue keys (proof, params, i)
    | .implementation value =>
      hypotheses := hypotheses.push
        ({ userName := ← mkFreshUserName `listed, type := ← inferType value, value }, i)
  return (← Search.Session.create definitions equations, hypotheses)

open Lean Meta Elab Tactic in
/-- Translate the main goal by `translate` with what the user lists for the request in `entries`,
read by what each one is: an implementation (a `HasProgramIn` or `HasProgramInO` statement) is added
as a local hypothesis in the form the translation composes, and so is tried as one; a definition,
named or given as the notation of a class method (`(· == ·)`), is unfolded where it is called
(`Search.Session.definitions`); an equation `∀ xs, lhs = rhs`, or `rhs = lhs` with `←`, replaces a
call matching its left side (`Search.Session.equations`), an equation of functions `f = g` being
used where `f` is applied. An entry that the translation does not use is an error: an implementation
that the result does not contain, or another entry that was never applied (one applied only in an
attempt given up later counts as used). The hypotheses are cleared from the goals left. -/
private def withListed (entries : Array Lean.Syntax)
    (translate : Search.Session → TacticM (List MVarId)) : TacticM (List MVarId) :=
    withMainContext do
  let (session, hypotheses) ← listedSession (← entries.mapM fun entry => elabListed entry)
  let (fvars, goal) ← (← getMainGoal).assertHypotheses (hypotheses.map (·.1))
  replaceMainGoal [goal]
  let obligations ← translate session
  -- An implementation is used where the result contains it.
  let proof ← instantiateMVars (.mvar goal)
  for ((_, i), fvar) in hypotheses.zip fvars do
    if proof.containsFVar fvar then session.used.modify (·.insert i)
  let used ← session.used.get
  for (entry, i) in entries.zipIdx do
    unless used.contains i do throwErrorAt entry "source translation: `{entry}` is not used"
  obligations.mapM fun g => fvars.foldrM (fun f g => g.tryClear f) g

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
/-- Translate the main `HasProgramInO` goal and return the remaining obligations. -/
private def proveSource (session : Search.Session) : TacticM (List MVarId) :=
    withComposedLocals <| withMainContext do
  let goal ← getMainGoal
  let saved ← saveState
  let context ← sourceContext
  try
    let original := (← instantiateMVars (← goal.getType)).consumeMData
    unless original.isAppOfArity ``HasProgramInO 8 do
      throwError "source_fun_prop expects a HasProgramIn goal, got {original}"
    let growth ← mkArrow original.getAppArgs[0]! (mkConst ``Nat)
    -- The requested program, like the growth, is compared with the produced one at the end.
    let program ← mkFreshExprMVar (← inferType original.getAppArgs[5]!)
    let target := original.setArg 5 program
      |>.setArg 6 (← mkFreshExprMVar growth) |>.setArg 7 (← mkFreshExprMVar growth)
    let some result ← sourceQuery (sourceSearch session #[]) context target |
      session.report
    let obligations ← finishProgram goal result
    replaceMainGoal []
    return obligations
  catch ex =>
    saved.restore
    throw ex

/-- A recursion method supplies ordinary callbacks and a decreasing measure. -/
declare_syntax_cat sourceRecursion
/-- The `recursion` method: the callbacks of a `Recursion`, its measure, and a proof that every
recursive call decreases the measure; the equations `finish_eq` and `resume_eq` are left as
goals. -/
syntax "recursion" " (" &"test" " := " term ")" " (" &"next" " := " term ")"
  " (" &"finish" " := " term ")" " (" &"resume" " := " term ")"
  " (" &"measure" " := " term ")" " (" &"decreases" " := " term ")" : sourceRecursion

open Lean Meta Elab Tactic Mathlib.Meta.FunProp in
private def proveRecursion (method : TSyntax `sourceRecursion) (session : Search.Session) :
    TacticM (List MVarId) := withComposedLocals <| withMainContext do
  let `(sourceRecursion| recursion (test := $test) (next := $next)
    (finish := $finish) (resume := $resume) (measure := $measure) (decreases := $decreases)) :=
    method | throwUnsupportedSyntax
  let goal ← getMainGoal
  let rest := (← getGoals).drop 1
  let args ← sourceGoalArgs goal
  let source := args[4]!
  let allowanceType ← mkArrow args[0]! (mkConst ``Nat)
  -- An encoded dependent result still describes an ordinary dependent source function.
  let f ← lambdaTelescope source fun xs body => do
    if body.isAppOfArity ``UniqueEncoding.encode 4 then
      mkLambdaFVars xs body.appArg!
    else pure source
  let constructor ← mkConstWithFreshMVarLevels ``Recursion.mk
  let (fields, _, resultType) ← forallMetaTelescope (← inferType constructor)
  unless ← isDefEq resultType (← mkAppM ``Recursion #[f]) do
    throwError "source recursion: could not determine the source function type"
  let r := mkAppN constructor fields
  for (index, value) in #[(3, test), (4, next), (5, finish), (6, resume)] do
    let value ← elabSourceTerm value (← inferType fields[index]!)
    fields[index]!.mvarId!.assign value
  Term.synthesizeSyntheticMVarsNoPostponing
  fields[9]!.mvarId!.assign (← elabSourceTerm measure allowanceType)
  fields[10]!.mvarId!.assign (← elabSourceTerm decreases (← inferType fields[10]!))
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut obligations := []
  for (index, tag) in #[(7, `finish_eq), (8, `resume_eq)] do
    let h ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType fields[index]!))
      (tag := tag)
    fields[index]!.mvarId!.assign h
    obligations := obligations ++ [h.mvarId!]
  let r ← instantiateMVars r
  let certify := certifyCallback session `recursion
  let hc ← certify `test (← instantiateMVars fields[3]!)
  let hs ← certify `next (← instantiateMVars fields[4]!)
  let hd ← certify `finish (← instantiateMVars fields[5]!)
  let resume ← instantiateMVars fields[6]!
  let returnType ← forallTelescope (← inferType resume) fun xs _ => do
    mkAppM ``Sigma #[← mkLambdaFVars #[xs[0]!] (← inferType xs[1]!)]
  let resume ← withLocalDeclD `x returnType fun x => do
    mkLambdaFVars #[x] (mkAppN resume #[← mkAppM ``Sigma.fst #[x], ← mkAppM ``Sigma.snd #[x]])
  let hr ← certify `resume resume
  -- The callbacks' encoding families agree with the recursion's by definition.
  let implementation ← Term.elabTerm (← `(Recursion.hasProgramInO $(← Term.exprToSyntax r)
    $(← Term.exprToSyntax hc) $(← Term.exprToSyntax hs) $(← Term.exprToSyntax hd)
    $(← Term.exprToSyntax hr))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let implementation ← instantiateMVars implementation
  let actual := (← inferType implementation).getAppArgs[4]!
  let equality ← withLocalDeclD `x args[0]! fun x => do
    let lhs ← mkAppM ``encode #[mkConst ``Tree, mkApp source x]
    let rhs ← mkAppM ``encode #[mkConst ``Tree, mkApp actual x]
    let proof ← typedSourceProof (← mkEq lhs rhs) (← mkEqRefl lhs)
    mkLambdaFVars #[x] proof
  let result ← mkAppM ``HasProgramInO.of_encode #[equality, implementation]
  let comparisons ← finishProgram goal result
  trace[source.translation] "source recursion: program combined"
  setGoals rest
  return obligations ++ comparisons
open Lean Elab Tactic in
/-- Close the growth comparisons and polynomial growths among `goals` by the discharger, `dominated`
unless one is given; a goal it does not close completely is left unchanged. -/
def dischargeGrowth (disch : Option (TSyntax ``Lean.Parser.Tactic.discharger))
    (goals : List MVarId) : TacticM (List MVarId) := do
  let tac ← match disch with
    | none => `(tacticSeq| dominated)
    | some d => match d with
      | `(Lean.Parser.Tactic.discharger| (discharger := $tac)) => pure tac
      | _ => throwUnsupportedSyntax
  goals.flatMapM fun goal => do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    -- Growth comparisons and polynomial growths alike.
    unless target.isAppOf ``Dominated || target.isAppOf ``IsPoly do return [goal]
    let saved ← saveState
    try
      if (← evalTacticAt tac goal).isEmpty then return []
    catch _ => pure ()
    saved.restore
    return [goal]

open Lean Meta in
/-- Put the goal tagged `time` before the one tagged `peak`: a comparison left by the translation
would otherwise precede a polynomial goal of the other growth. -/
private def timeBeforePeak (goals : List MVarId) : MetaM (List MVarId) := do
  let tagged (tag : Name) (goal : MVarId) : MetaM Bool :=
    return (← goal.getTag).eraseMacroScopes == tag
  let some peak ← goals.findM? (tagged `peak) | return goals
  let (before, after) := goals.span (· != peak)
  let some time ← after.findM? (tagged `time) | return goals
  return before ++ time :: after.erase time

open Lean Meta Elab Tactic in
/-- Translate a source function and reduce its model time-space bound to arithmetic goals. -/
private def modelFunPropCore (disch : Option (TSyntax ``Lean.Parser.Tactic.discharger))
    (translate : TacticM (List Lean.MVarId)) : TacticM Unit := do
  let originalGoals ← getGoals
  setGoals (originalGoals.take 1)
  let target ← (← getMainGoal).getType
  let machine := target.isAppOf ``TimeSpaceModel.ComputableIn
  let program := target.consumeMData.isAppOf ``HasProgramIn
  let polynomial := (target.find? (·.isConstOf ``FP)).isSome
  let asymptotic := (target.find? (·.isConstOf ``FDTISP)).isSome
  unless machine || program || polynomial || asymptotic do
    throwError "model_fun_prop expects a tree ComputableIn, HasProgramIn, FP or FDTISP target"
  let powers ← if let some application := target.find? (·.isAppOf ``FDTISP) then do
      let args := application.getAppArgs
      let exponent (f : Lean.Expr) : MetaM (Option Nat) :=
        withLocalDeclD `n (mkConst ``Nat) fun n => do
          let body := (mkApp (← whnf f) n).headBeta
          if body.isAppOf ``HPow.hPow || body.isAppOf ``Nat.pow then
            let args := body.getAppArgs
            if args[args.size - 2]! == n then return ← getNatValue? args.back!
          return none
      let t ← exponent args[args.size - 2]!
      let s ← exponent args.back!
      pure (do let t ← t; let s ← s; if s > 0 then some (t, s) else none)
    else pure none
  if program then
    replaceMainGoal (← programInGoals (← getMainGoal))
  else if machine then
    evalTactic (← `(tactic| refine HasProgramInO.computableIn_of_dominated
      (program := ?program) (hf := ?implementation) (t := ?time_bound) (p := ?peak_bound)
      ?time ?peak))
  else if polynomial && (target.find? (·.isConstOf ``TimeSpaceModel.sizeCostTree)).isSome then
    evalTactic (← `(tactic| refine HasProgramInO.mem_fp_sizeCost (program := ?program)
      (hf := ?implementation) (t := ?time_bound) (p := ?peak_bound) ?time ?peak))
  else if polynomial then
    evalTactic (← `(tactic| refine HasProgramInO.mem_fp (program := ?program)
      (hf := ?implementation) (t := ?time_bound) (p := ?peak_bound) ?time))
  else if let some (t, s) := powers then
    evalTactic (← `(tactic| refine HasProgramInO.mem_fdtisp_pow (program := ?program)
      (hf := ?implementation) (t := $(quote t)) (s := $(quote s)) (by decide)))
  else
    evalTactic (← `(tactic| refine HasProgramInO.mem_fdtisp_of_dominated (program := ?program)
      (hf := ?implementation) (t := ?time_bound) (p := ?peak_bound) ?time ?peak))
  let pending ← getGoals
  let some implementation ← pending.findM? fun g =>
      return (← g.getType).consumeMData.isAppOf ``HasProgramInO |
    throwError "source model: missing implementation"
  setGoals [implementation]
  let obligations ← translate
  let remaining ← (pending.erase implementation).filterM fun g => return !(← g.isAssigned)
  let left ← timeBeforePeak (← dischargeGrowth disch (obligations ++ remaining))
  setGoals (left ++ originalGoals.drop 1)

open Lean Elab Tactic in
/-- Reduce a `HasProgramIn` goal or a model time-space bound to its implementation goal, closed by
`translate`; the obligations left and the growth goals pass through `dischargeGrowth` with `disch`.
On failure the state is restored. -/
def modelFunProp (disch : Option (TSyntax ``Lean.Parser.Tactic.discharger))
    (translate : TacticM (List Lean.MVarId)) : TacticM Unit := do
  let saved ← saveState
  try modelFunPropCore disch translate
  catch ex => saved.restore; throw ex

open Lean Elab Tactic in
/-- Run `source_fun_prop`, or `model_fun_prop` if `model`, from its syntax `stx`, whose arguments 1
and 2 are the optional `(disch := tac)` and `[...]`: translate the main goal by `translate` with
what the entries list (`withListed`). A `HasProgramIn` goal or a model bound is reduced to its
implementation first (`modelFunProp`); the growth goals left pass through `dischargeGrowth` with the
discharger. -/
def evalSourceFunProp (model : Bool) (stx : Syntax)
    (translate : Search.Session → TacticM (List MVarId)) : TacticM Unit := do
  let disch := (stx.getArg 1).getOptional?.map (⟨·⟩)
  let entries := (stx.getArg 2).getOptional?.elim #[] (·.getArg 1 |>.getSepArgs)
  let translate := withListed entries translate
  -- Growth predicates are met by the translated growths.
  if model || (← instantiateMVars (← getMainTarget)).consumeMData.isAppOf ``HasProgramIn then
    return ← modelFunProp disch translate
  let obligations ← dischargeGrowth disch (← translate)
  setGoals (obligations ++ (← getGoals))

/-- Reduce a model time-space bound of a source function to its translation and arithmetic goals;
the options and methods are those of `source_fun_prop`, and the growth comparisons left are
discharged as there. -/
syntax (name := modelFunPropStx) "model_fun_prop" (Lean.Parser.Tactic.discharger)?
  (sourceEntries)? : tactic

open Lean Elab Tactic in
/-- The tactics `source_fun_prop` and `model_fun_prop` without a method. -/
@[tactic sourceFunProp, tactic modelFunPropStx]
def evalFunProp : Tactic := fun stx =>
  evalSourceFunProp (stx.isOfKind ``modelFunPropStx) stx proveSource

@[tactic_alt modelFunPropStx]
syntax (name := modelFunPropRecursion) "model_fun_prop" (Lean.Parser.Tactic.discharger)?
  (sourceEntries)? " using " sourceRecursion : tactic
@[tactic_alt sourceFunProp]
syntax (name := sourceFunPropRecursion) "source_fun_prop" (Lean.Parser.Tactic.discharger)?
  (sourceEntries)? " using " sourceRecursion : tactic

open Lean Elab Tactic in
/-- The tactics `source_fun_prop` and `model_fun_prop` with `using recursion (…)`. -/
@[tactic sourceFunPropRecursion, tactic modelFunPropRecursion]
def evalFunPropRecursion : Tactic := fun stx =>
  evalSourceFunProp (stx.isOfKind ``modelFunPropRecursion) stx (proveRecursion ⟨stx.getArg 4⟩)

open Lean Meta Mathlib.Meta.FunProp in
/-- Select the implementation `name` for later translations, as `kind`: as a function theorem of
`fun_prop` and by the pattern of its source. It is not checked against the implementations already
selected; overlapping selections are left to review. -/
private def addSelected (name : Name) (kind : AttributeKind) : MetaM Unit := do
  sourceSavedImplementationExt.add name kind
  addTheorem name kind
  Search.addSourcePattern name kind

/-- Select the program of a function for later translations: a named implementation, a theorem
concluding `HasProgramIn` or `HasProgramInO`. Local and scoped registrations use `fun_prop`. -/
syntax (name := programAttribute) "program" : attr

open Lean Meta Elab Mathlib.Meta.FunProp in
initialize registerBuiltinAttribute {
  name := `programAttribute
  descr := "select the program of a function for later translations"
  applicationTime := .afterCompilation
  add := fun name stx kind => MetaM.run' do
    let saved ← getEnv
    try
      let `(attr| program) := stx | throwUnsupportedSyntax
      let info ← getConstInfo name
      if ← forallTelescope info.type fun _ type => return type.isAppOf ``HasProgramIn then
        -- `fun_prop` takes declarations concluding `HasProgramInO`: an unexported one restates it.
        let certificate ← forallTelescope info.type fun parameters _ => withoutExporting do
          let some result ← composedProgram?
              (mkAppN (mkConst name (info.levelParams.map mkLevelParam)) parameters) |
            throwError "`program` expects an implementation"
          let closure ← Closure.mkValueTypeClosure (← mkForallFVars parameters (← inferType result))
            (← mkLambdaFVars parameters result) false
          let certificate ← mkFreshUserName (name ++ `sourceProgram)
          addDecl <| .thmDecl { name := certificate, type := closure.type, value := closure.value
                                levelParams := closure.levelParams.toList }
          pure certificate
        addSelected certificate kind
        return
      if ← forallTelescope info.type fun _ type =>
          return type.isAppOfArity ``HasProgramInO 8 then
        addSelected name kind
        return
      throwError "`program` expects a named implementation"
    catch ex =>
      setEnv saved
      throw ex
}

end Complexity.TreeProgram.Source
