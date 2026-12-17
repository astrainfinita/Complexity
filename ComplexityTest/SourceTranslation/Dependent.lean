/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Library

open Complexity TreeProgram Complexity.TreeProgram.Source
open Complexity.TreeProgram.Source.Internal (HasProgramInO)
namespace ComplexityTest.SourceTranslation.Dependent

-- A dependent callback borrows a represented vector from its full runtime environment.
example {α : Type*} [UniqueEncoding Tree α] := (by source_fun_prop : HasProgramInO
    (fun p : Σ x : (Σ n, FinVector α n × List (Fin n)), Fin x.1 => p.1.2.1.get p.2) _ _ _)

-- Both indices must survive closure, including the dependency in the result's type.
example := (by source_fun_prop : HasProgramInO
    (fun p : Σ x : (Σ n, Σ k, FinVector (Fin k) n × List (Fin n)), Fin x.1 =>
      (p.1.2.2.1.get p.2).val) _ _ _)

-- Polymorphic operations on `Option` compose across a dependent element type.
example := (by source_fun_prop : HasProgramInO (fun x : Σ n, Option (Fin n) => someValue x.2) _ _ _)

-- Guards closed-index `FinVector` projection (`encode_finVector_get_apply` in `O(1)`) and dynamic
-- `FinVector` lookup (`encode_finVector_get_eq_someValue` at `low` priority).
example : HasProgramIn (fun x : Σ n, FinVector (Fin n) 1 => (x.2.get 0).val) hole(⊢ p)
    IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole p using programFinVectorClosedGetGuard
  fill_hole p in source_fun_prop

example : HasProgramIn (fun x : Σ n, Σ m, FinVector (Fin m) n × Fin n =>
    (x.2.2.1.get x.2.2.2).val) hole(⊢ p) IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole p using programFinVectorDynamicGetGuard
  fill_hole p in source_fun_prop

def shiftWire (x : ℕ × (Σ n, Fin n)) := (Fin.natAdd x.1 x.2.2).val

-- Guards the view `Fin.val_natAdd`: the value of a shifted index is a sum of numbers.
example := (by source_fun_prop [shiftWire] : HasProgramInO shiftWire _ _ _)

-- A selected implementation of a definition with a `source_view` rewrite is not bypassed by
-- `assembly?` inside a constructor (including after a `source_view` rewrite step).
private def opaqueFinVec {n : ℕ} (v : FinVector (Fin n) n) : FinVector (Fin n) n := v

private theorem encode_opaqueFinVec {n : ℕ} (v : FinVector (Fin n) n) :
    ⌜opaqueFinVec v⌝ₜ = ⌜v⌝ₜ := rfl

attribute [local source_view, local dominated_expand] encode_opaqueFinVec in
example (q : Value → Code Value)
    (h : HasProgramInO (fun x : Σ n, FinVector (Fin n) n => opaqueFinVec x.2) q
      (fun x => ⌜x⌝ₜ.size ^ 2) (fun x => ⌜x⌝ₜ.size)) :
    HasProgramIn (fun x : Σ n, FinVector (Fin n) n =>
      (⟨x.1, (opaqueFinVec x.2).map Fin.castSucc⟩ : Σ n, FinVector (Fin (n + 1)) n))
      (fun v => do
        let a ← Code.eval (v.expression.subtree [false])
        let b ← q v
        Code.eval (.pair a.expression b.expression))
      IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  source_fun_prop

attribute [local source_view, local dominated_expand] encode_opaqueFinVec in
example (q : Value → Code Value)
    (_h : HasProgramInO (fun x : Σ n, FinVector (Fin n) n => opaqueFinVec x.2) q
      (fun x => ⌜x⌝ₜ.size ^ 2) (fun x => ⌜x⌝ₜ.size)) : True := by
  fail_if_success
    have : HasProgramIn (fun x : Σ n, FinVector (Fin n) n =>
        (⟨x.1, (opaqueFinVec x.2).map Fin.castSucc⟩ : Σ n, FinVector (Fin (n + 1)) n))
        (fun v => Code.eval (.pair (v.expression.subtree [false])
          (v.expression.subtree [true])))
        IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
      source_fun_prop
  trivial

-- Closing the environment cannot turn pointwise implementations into one algorithm.
example (f : ℕ → Bool → Bool) (program : ℕ → Value → Code Value) (t p : ℕ → Bool → ℕ)
    (_h : ∀ n, HasProgramInO (f n) (program n) (t n) (p n)) : True := by
  fail_if_success
    have := (by source_fun_prop : HasProgramInO (fun p : Σ x : ℕ × List Bool, Bool => f p.1.1 p.2)
      _ (fun _ => 1) (fun _ => 1))
  trivial

/-- A helper on lists whose element type has an index. -/
def lenOf {n : ℕ} (v : List (Fin n)) : ℕ := v.length

-- Guards that a called definition is not unfolded where the type of its argument depends on the
-- input (plan W70): without a selected implementation the call is rejected, as at a fixed index,
-- and the error says that the implementation needs the index in its input. The summand `x.2` is
-- kept from when a source that was `lenOf` itself up to a projection was unfolded without being
-- listed.
/-- `lenOf` needs a selected implementation with the index in its input -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Σ n, List (Fin n)) × ℕ => lenOf x.1.2 + x.2) _ _ _)

theorem hasProgramIn_lenOf {n : ℕ} : HasProgramIn (lenOf (n := n)) hole(⊢ program)
    (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLenOf
  fill_hole program in source_fun_prop [lenOf]

-- Records that an implementation selected at each index is not used where the index is a part of
-- the input, its growths being stated index by index: the call is rejected with the same error.
attribute [local program] hasProgramIn_lenOf in
/-- `lenOf` needs a selected implementation with the index in its input -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Σ n, List (Fin n)) × ℕ => lenOf x.1.2 + x.2) _ _ _)

theorem hasProgramIn_lenOf_snd : HasProgramIn (fun x : Σ n, List (Fin n) => lenOf x.2)
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLenOfSnd
  fill_hole program in source_fun_prop [lenOf]

section
attribute [local program] hasProgramIn_lenOf_snd

theorem hasProgramIn_indexedSum :
    HasProgramIn (fun x : (Σ n, List (Fin n)) × ℕ => lenOf x.1.2 + x.2)
      hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programIndexedSum
  fill_hole program in source_fun_prop

-- Guards that the call goes through the implementation selected on that input, not through the
-- body of `lenOf`: the program of the caller mentions `programLenOfSnd`.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programIndexedSum).bind (·.value?)
    | throwError "`programIndexedSum` has no value"
  unless program.getUsedConstants.contains ``programLenOfSnd do
    throwError "`programIndexedSum` does not call `programLenOfSnd`"

end

/-- A predicate decided by an instance, with no implementation selected for the test. -/
def isZero (n : ℕ) : Prop := n = 0

instance : DecidablePred isZero := fun n => decidable_of_iff (n == 0) (by simp [isZero])

-- Guards that the error speaks of an index only where a value of an indexed type is passed: the
-- instance of `decide` mentions the input in its type, and no index is involved here.
/-- needs a selected implementation (register one with `[program]` -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : ℕ × Bool => decide (isZero x.1) && x.2) _ _ _)

/-- A helper whose value has an index, called under a data projection below. -/
def shiftOf {n : ℕ} (j : Fin n) : Fin (n + n) := Fin.natAdd n j

-- Guards that a called definition under a data projection is not unfolded: the call is rejected
-- like the one for `lenOf` above (plan W70). Before 2026-12-16 reading the projection at default
-- transparency unfolded `shiftOf`, and this source translated without a selected implementation.
/-- `shiftOf` needs a selected implementation with the index in its input -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Σ n, Fin n) × ℕ => (shiftOf x.1.2).val + x.2) _ _ _)

/-- A point, whose `+` has no selected implementation. -/
@[tree_encoding]
structure Pt where
  x : ℕ
  y : ℕ

instance : Add Pt := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

-- Guards that a class method under a data projection is not unfolded through its instance: under
-- `.x` the sum is computed first and its field read, so that the `+` of `Pt` is rejected as it is
-- without a projection (the second example; plan W70). Before 2026-12-16 the projection was read
-- at default transparency, which unfolded the `+` of `Pt` through its instance, and the first
-- source translated by the program of `+` on ℕ.
/-- error: source translation: `HAdd.hAdd` at `HAdd Pt Pt Pt` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun x : Pt × Pt => (x.1 + x.2).x) _ _ _)

/-- error: source translation: `HAdd.hAdd` at `HAdd Pt Pt Pt` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Pt × Pt) × Bool => (x.1.1 + x.1.2, x.2)) _ _ _)

/-- A point computed from a number, with a selected implementation (below). -/
def ptOf (n : ℕ) : Pt := ⟨n, n + 1⟩

theorem hasProgramIn_ptOf : HasProgramIn ptOf hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtOf
  fill_hole program in source_fun_prop [ptOf]

section
attribute [local program] hasProgramIn_ptOf

theorem hasProgramIn_ptOf_y : HasProgramIn (fun n : ℕ => (ptOf n).y)
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtOfY
  fill_hole program in source_fun_prop

-- Guards a field of a structure that a function with a selected implementation returns: the
-- structure is computed by that implementation and its field read; the program of the caller
-- mentions `programPtOf`.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programPtOfY).bind (·.value?)
    | throwError "`programPtOfY` has no value"
  unless program.getUsedConstants.contains ``programPtOf do
    throwError "`programPtOfY` does not call `programPtOf`"

/-- Two points computed from a number, with a selected implementation (below). -/
def ptsOf (n : ℕ) : Pt × Pt := (ptOf n, ⟨n + 2, n⟩)

theorem hasProgramIn_ptsOf :
    HasProgramIn ptsOf hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtsOf
  fill_hole program in source_fun_prop [ptsOf]

attribute [local program] hasProgramIn_ptsOf

theorem hasProgramIn_ptsOf_snd_x : HasProgramIn (fun n : ℕ => (ptsOf n).2.x)
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtsOfSndX
  fill_hole program in source_fun_prop

-- Guards two levels of fields of a structure that a function with a selected implementation
-- returns: the innermost structure `ptsOf n` depends on the input, so it is computed by that
-- implementation and the fields read; the program of the caller mentions `programPtsOf`.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programPtsOfSndX).bind (·.value?)
    | throwError "`programPtsOfSndX` has no value"
  unless program.getUsedConstants.contains ``programPtsOf do
    throwError "`programPtsOfSndX` does not call `programPtsOf`"

end

section Nested

/-! Nested data projections. The structure that a chain of data projections reads from is the
innermost one: `fnExt` in `fnExt.f`, which is `FnBase.f fnExt.toFnBase` as `FnExt` extends
`FnBase`, and `fnPair` in `fnPair.2.1`. A listed definition there is unfolded one level, as
`simp only [fnExt]` does; one not listed is reported by the field read. Before 2026-12-16 only the
structure of the outer projection was looked at: the inner projection (`FnExt.toFnBase`,
`Prod.snd`) was reported, and listing the definition did not help. -/

/-- Functions as fields. -/
structure FnBase where
  f : ℕ → ℕ

/-- A structure extending `FnBase`. -/
structure FnExt extends FnBase where
  g : ℕ → ℕ

/-- A structure of functions, closed. -/
def fnExt : FnExt := { f := fun n => n + 1, g := fun n => n }

/-- A closed pair holding a function. -/
def fnPair : ℕ × ((ℕ → ℕ) × ℕ) := (0, (fun n => n + 1, 0))

-- Guards the listed definition below the parent projection of `extends`.
example := (by source_fun_prop [fnExt] : HasProgramInO (fun x : ℕ => fnExt.f x) _ _ _)

-- Guards the listed definition below two projections of pairs.
example := (by source_fun_prop [fnPair] : HasProgramInO (fun x : ℕ => fnPair.2.1 x) _ _ _)

-- Guards the report where the innermost structure is not listed: it names the field read, the
-- whole chain, and the definition to list.
/-- error: source translation: `fnExt.f` needs a selected implementation (register one with
`[program]`, or unfold `fnExt` with `source_fun_prop [fnExt]`) -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ => fnExt.f x) _ _ _)

/-- error: source translation: `fnPair.2.1` needs a selected implementation (register one with
`[program]`, or unfold `fnPair` with `source_fun_prop [fnPair]`) -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ => fnPair.2.1 x) _ _ _)

/-- A structure whose field gives a structure of functions. -/
structure FnFamily where
  foo : ℕ → FnBase

/-- A closed family. -/
def fnFamily : FnFamily := ⟨fun n => ⟨fun m => n + m⟩⟩

-- Guards a projection in the chain that takes an argument besides its structure, here the input:
-- the listed `fnFamily` is unfolded below it.
example := (by source_fun_prop [fnFamily] :
  HasProgramInO (fun x : ℕ => (fnFamily.foo x).f x) _ _ _)

-- Records a limit (the kind of plan W38): where the structure read, `fnFamily.foo x`, depends on
-- the input, it is computed first, by the composition, but its fields are functions, which have no
-- code, and the composition throws while looking for its encoding. Listing `fnFamily` (above)
-- translates it. If the composition reports this instead, the message changes.
/-- error: failed to synthesize
  UniqueEncoding Complexity.Tree (FnBase × ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true`
command. -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ => (fnFamily.foo x).f x) _ _ _)

/-- A family of points. -/
structure PtFamily where
  foo : ℕ → Pt

/-- A closed family of points. -/
def ptFamily : PtFamily := ⟨fun n => ⟨n, n + 1⟩⟩

theorem hasProgramIn_ptFamilyFoo : HasProgramIn (fun n => ptFamily.foo n) hole(⊢ program)
    (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtFamilyFoo
  fill_hole program in source_fun_prop [ptFamily]

-- Guards that a structure read that depends on the input, `ptFamily.foo x`, is a request of its
-- own before anything is reported: without a selected implementation, that request reports its
-- field read, `ptFamily.foo`, and the definition to list.
/-- error: source translation: `ptFamily.foo` needs a selected implementation (register one with
`[program]`, or unfold `ptFamily` with `source_fun_prop [ptFamily]`)
source path: fun x => (ptFamily.foo x).y → fun x => ptFamily.foo x -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ => (ptFamily.foo x).y) _ _ _)

section
attribute [local program] hasProgramIn_ptFamilyFoo

theorem hasProgramIn_ptFamilyFoo_y : HasProgramIn (fun x : ℕ => (ptFamily.foo x).y)
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programPtFamilyFooY
  fill_hole program in source_fun_prop

-- Guards the same with a selected implementation of `ptFamily.foo`: the point is computed by it
-- and its field read; the program of the caller mentions `programPtFamilyFoo`.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programPtFamilyFooY).bind (·.value?)
    | throwError "`programPtFamilyFooY` has no value"
  unless program.getUsedConstants.contains ``programPtFamilyFoo do
    throwError "`programPtFamilyFooY` does not call `programPtFamilyFoo`"

end

/-- A recursive definition giving a structure of functions. -/
def fnExtRec : ℕ → FnExt
  | 0 => fnExt
  | n + 1 => fnExtRec n

-- Guards the hint where the innermost structure is a recursive definition that is not listed: a
-- recursive definition is not unfolded even when listed, so the hint is an equation for the field
-- read.
/-- error: source translation: `(fnExtRec 2).f` needs a selected implementation (register one with
`[program]`, or list an equation for it in `source_fun_prop [...]`) -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ => (fnExtRec 2).f x) _ _ _)

end Nested

-- Pure environment extraction must not reproduce itself as a subgoal.
open Lean in
run_elab do
  let fn ← Elab.Term.elabTerm (← `(fun p :
      Σ x : (Σ n, (Fin n → Nat) × List (Fin n)), Fin x.1 =>
    (⟨p.1.1, p.1.2.1, p.2⟩ : Σ n, (Fin n → Nat) × Fin n))) none
  if (← Environment.decomposition? fn).isSome then
    throwError "environment decomposition made no progress"

-- Guards that normalizing a data projection unfolds no definition: the projection of a
-- constructor is its field as written, `a + b`, not `a.add b`, the sum unfolded through its
-- instance (plan W70). No translation in the library or the tests depends on this; before
-- 2026-12-16 the field was reduced at default transparency.
open Lean Meta in
run_elab do
  let fn ← instantiateMVars (← Elab.Term.elabTerm
    (← `(fun (a b : ℕ) (h : a + b < 10) => (⟨a + b, h⟩ : Fin 10).val)) none)
  lambdaTelescope fn fun _ body => do
    let value ← Environment.normalizeProjections body
    unless value.isAppOfArity ``HAdd.hAdd 6 do
      throwError "`normalizeProjections` gives `{value}`, not the sum"

section Numeral

/-! The numeral `0 : Fin (x + 2)`, at a type depending on the input, under `Fin.castSucc`,
`Fin.succ` and the value `↑`. A data projection of the numeral is not reduced through its instance,
so that `↑(0 : Fin (x + 2))` is not unfolded to `0 % (x + 2)`, which has no selected implementation
(plan W105 (2b)). Before 2026-12-16 the first example of `castSuccZero` and those of
`castSuccCastSuccZero`, `succZero` and `valZero` failed with
`` `HMod.hMod` at `HMod ℕ ℕ ℕ` needs a selected implementation ``; the other five passed and guard
the neighbouring forms. -/

/-- `castSucc` of the numeral. -/
def castSuccZero (x : ℕ) : Fin (x + 2 + 1) := Fin.castSucc (0 : Fin (x + 2))
example := (by source_fun_prop [castSuccZero] : HasProgramInO castSuccZero _ _ _)

/-- The numeral alone. -/
def numeralZero (x : ℕ) : Fin (x + 2) := (0 : Fin (x + 2))
example := (by source_fun_prop [numeralZero] : HasProgramInO numeralZero _ _ _)

/-- Two `castSucc`s of the numeral. -/
def castSuccCastSuccZero (x : ℕ) : Fin (x + 2 + 1 + 1) :=
  Fin.castSucc (Fin.castSucc (0 : Fin (x + 2)))
example := (by source_fun_prop [castSuccCastSuccZero] :
  HasProgramInO castSuccCastSuccZero _ _ _)

/-- `castSucc` of zero written as `Fin.mk`. -/
def castSuccMkZero (x : ℕ) : Fin (x + 2 + 1) := Fin.castSucc ⟨0, by omega⟩
example := (by source_fun_prop [castSuccMkZero] : HasProgramInO castSuccMkZero _ _ _)

/-- `succ` of the numeral. -/
def succZero (x : ℕ) : Fin (x + 2 + 1) := Fin.succ (0 : Fin (x + 2))
example := (by source_fun_prop [succZero] : HasProgramInO succZero _ _ _)

/-- `castSucc` of `Fin.last`. -/
def castSuccLast (x : ℕ) : Fin (x + 2 + 1) := Fin.castSucc (Fin.last (x + 1))
example := (by source_fun_prop [castSuccLast] : HasProgramInO castSuccLast _ _ _)

/-- The value of the numeral, a natural number. -/
def valZero (x : ℕ) : ℕ := ((0 : Fin (x + 2)) : ℕ)
example := (by source_fun_prop [valZero] : HasProgramInO valZero _ _ _)

/-- Two `castSucc`s of `Fin.last`: one view step leaves `↑(castSucc (last x))`. -/
def castSuccCastSuccLast (x : ℕ) : Fin (x + 1 + 1 + 1) :=
  Fin.castSucc (Fin.castSucc (Fin.last x))
example := (by source_fun_prop [castSuccCastSuccLast] :
  HasProgramInO castSuccCastSuccLast _ _ _)

/-- A view equation doing both steps of `castSuccZero` at once. -/
theorem val_castSucc_zero (n : ℕ) : ((Fin.castSucc (0 : Fin (n + 2)) : Fin (n + 2 + 1)) : ℕ) = 0 :=
  rfl

section
attribute [local source_view] val_castSucc_zero
example := (by source_fun_prop [castSuccZero] : HasProgramInO castSuccZero _ _ _)
end

/-! The numerals `1` and `2` are computed through their values, by the views `Fin.val_one` and
`Fin.val_two` (2026-12-16; before, they failed with
`` `OfNat.ofNat` needs a selected implementation ``). -/

/-- The numeral one. -/
def numeralOne (x : ℕ) : Fin (x + 2) := (1 : Fin (x + 2))
example := (by source_fun_prop [numeralOne] : HasProgramInO numeralOne _ _ _)

/-- The value of the numeral one. -/
def valOne (x : ℕ) : ℕ := ((1 : Fin (x + 2)) : ℕ)
example := (by source_fun_prop [valOne] : HasProgramInO valOne _ _ _)

/-- The value of the numeral two. -/
def valTwo (x : ℕ) : ℕ := ((2 : Fin (x + 3)) : ℕ)
example := (by source_fun_prop [valTwo] : HasProgramInO valTwo _ _ _)

/-- The value of the numeral three. -/
def valThree (x : ℕ) : ℕ := ((3 : Fin (x + 4)) : ℕ)

-- Records a limit: a numeral at a type depending on the input is computed only through a view of
-- its value, and Lean states such views for `0`, `1` and `2` only. If a general rule for numerals
-- is added, this example passes.
/-- error: source translation: `OfNat.ofNat` needs a selected implementation (register one with
`[program]`, or list `OfNat.ofNat` or an equation for it in `source_fun_prop [...]`)
source path: valThree → fun x => ↑3 → fun x => 3 -/
#guard_msgs in
example := (by source_fun_prop [valThree] : HasProgramInO valThree _ _ _)

end Numeral

section Let

/-! A `let` is translated as the Lean compiler compiles one: a proof, a proposition or a type is
substituted and data is computed once, also where the type of the value depends on the input or
the body needs the value (plan W105 (4)). Where a test counts the calls of `programAdd` in a
program, each call computes a sum anew. -/

/-- The occurrences of the constant `c` in `e`. -/
def occurrences (c : Lean.Name) : Lean.Expr → ℕ
  | .const n _ => if n == c then 1 else 0
  | .app f a => occurrences c f + occurrences c a
  | .lam _ t b _ | .forallE _ t b _ => occurrences c t + occurrences c b
  | .letE _ t v b _ => occurrences c t + occurrences c v + occurrences c b
  | .mdata _ e | .proj _ _ e => occurrences c e
  | _ => 0

open Lean in
/-- Fail unless the program `program` calls `callee` exactly `n` times. -/
def expectCalls (program callee : Name) (n : ℕ) : CoreM Unit := do
  let some value := ((← getEnv).find? program).bind (·.value?)
    | throwError "`{program}` has no value"
  let count := occurrences callee value
  unless count == n do throwError "`{program}` calls `{callee}` {count} times, not {n}"

-- Guards that a value whose type depends on the input is paired with the input in a `Σ` and
-- computed once, though used twice.
theorem hasProgramIn_letDependent : HasProgramIn (fun x : ℕ × ℕ =>
      let i : Fin (x.1 + x.2 + 1) := Fin.last (x.1 + x.2)
      (i, i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetDependent
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetDependent ``programAdd 1

-- Guards the same in a `map` callback, whose input is the element with the environment.
theorem hasProgramIn_letDependentMap : HasProgramIn (fun xs : List ℕ =>
      xs.map fun n => let i : Fin (n + n + 1) := Fin.last (n + n); (i.val, i.val))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetDependentMap
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetDependentMap ``programAdd 1

-- Guards two `let`s in a row, the type of the second one using the first one: each value is
-- computed once, one sum each.
theorem hasProgramIn_letTwo : HasProgramIn (fun x : ℕ × ℕ =>
      let n := x.1 + x.2
      let i : Fin (n + n + 1) := Fin.last (n + n)
      (i, i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetTwo
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetTwo ``programAdd 2

-- Guards where a value that the body needs is computed. Lean states the proof below about
-- `↑(Fin.last (x.1 + x.2))`, not about a variable `i`, so the body type-checks only with the value:
-- the pair also carries the value's equation, and `i` reads the value as `withProgram`. All three
-- uses of `i` read it, also the one under the data projection `i.val`, where the marker is kept:
-- the program calls `programAdd` once (plan W105 (2b), W70). Before 2026-12-16 reading the
-- projection at default transparency unfolded the marker, and `i.val` computed the sum again.
theorem hasProgramIn_letValue : HasProgramIn (fun x : ℕ × ℕ =>
      let i : Fin (x.1 + x.2 + 1) := Fin.last (x.1 + x.2)
      ((⟨i.val, by omega⟩ : Fin (x.1 + x.2 + 2)), i, i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValue
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValue ``programAdd 1

-- Guards the same in a `map` callback: the callback reads `i` and `i.val` from its environment. The
-- program calls `programAdd` once, for the value. Before 2026-12-16 the callback computed `i.val`
-- again, once per element.
theorem hasProgramIn_letValueMap : HasProgramIn (fun x : ℕ × ℕ =>
      let i : Fin (x.1 + x.2 + 1) := Fin.last (x.1 + x.2)
      (List.range x.1).map fun _ => ((⟨i.val, by omega⟩ : Fin (x.1 + x.2 + 2)), i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValueMap
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValueMap ``programAdd 1

-- Guards a `let` bound inside a callback whose body needs the value: the input of the outer
-- function is the callback's environment with the value and its equation, and the element type
-- depends on the input.
theorem hasProgramIn_letValueInMap : HasProgramIn (fun x : ℕ =>
      (FinVector.finRange x).map fun j =>
        let k : Fin (x + 1) := j.castSucc
        ((⟨k.val, by omega⟩ : Fin (x + 2)), k))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValueInMap
  fill_hole program in source_fun_prop

-- Guards two `let`s in a row, both values needed by the body: the sum is computed once, for `n`.
-- `i.val` reads a stored value either way: now that of `i`, whose marker stays under the data
-- projection (guarded by `hasProgramIn_letValue`); until 2026-12-16 that of `n`, `i.val` being
-- reduced at default transparency to the marker of `n`, which came to the head only after
-- normalization (that path is now guarded after `unselectedSum` below).
theorem hasProgramIn_letValueTwo : HasProgramIn (fun x : ℕ × ℕ =>
      let n := x.1 + x.2
      let i : Fin (n + 1) := Fin.last n
      ((⟨i.val, by omega⟩ : Fin (x.1 + x.2 + 2)), i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValueTwo
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValueTwo ``programAdd 1

-- Guards a proof that is true only of the value: `x.1 < n + 1` does not hold for every `n`. The
-- value is computed once; the other two calls are the sums in the body.
theorem hasProgramIn_letValueProof : HasProgramIn (fun x : ℕ × ℕ =>
      let n := x.1 + x.2
      (⟨x.1, by omega⟩ : Fin (n + 1)).val + n + n)
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValueProof
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValueProof ``programAdd 3

-- Guards that a proof bound by `have` is substituted, as the compiler does.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  have h : x.1 ≤ x.1 + x.2 := by omega
  (⟨x.1, Nat.lt_succ_of_le h⟩ : Fin (x.1 + x.2 + 1)).val) _ _ _)

-- Guards that a proposition bound by `let` is substituted.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  let P : Prop := x.1 ≤ x.2
  decide P) _ _ _)

/-- A sum with no selected implementation. -/
def unselectedSum (x : ℕ × ℕ) : ℕ := x.1 + x.2

-- Guards that a value written with `withProgram` by hand is computed as the expression given for
-- it: `unselectedSum` has no implementation, and the program is that of `x.2 + x.1`.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  withProgram (unselectedSum x) (x.2 + x.1) (by rw [unselectedSum, Nat.add_comm])) _ _ _)

-- Guards a marker that comes to the head only after the source is normalized, the projection of a
-- constructor being reduced: without that, the translation reports `withProgram`.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  (withProgram (unselectedSum x) (x.2 + x.1) (by rw [unselectedSum, Nat.add_comm]), x.1).1) _ _ _)

-- Guards that a stated growth is compared without the marker `withProgram`: left in the peak,
-- the marker hides the value from `dominated`, which then fails.
example : HasProgramIn (fun x : ℕ × ℕ =>
    let i : Fin (x.2 + 1) := Fin.last x.2
    ((⟨i.val, by omega⟩ : Fin (x.2 + 2)), i))
    hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLetValueStated
  fill_hole program in source_fun_prop

end Let

section Match

/-! A `match` on a computed value names the value by a `let` (plan W57), which is translated as in
the section above: the `match` then eliminates a part of the input, also where the type of the value
depends on the input and in a `map` callback. Last, entries read with a bound (plan W130). -/

-- Guards a `match` on a computed value whose branches use the input.
example := (by source_fun_prop : HasProgramInO (fun x : List Bool × ℕ =>
  match x.1[x.2]? with
  | none => x.2
  | some b => if b then x.2 + 1 else 0) _ _ _)

-- Guards that the value is computed once, also where a branch uses it again: as with
-- `generalize`, every occurrence of the value is the variable of the `let`.
theorem hasProgramIn_matchValueOnce : HasProgramIn (fun x : List Bool × ℕ =>
      match x.1[x.2]? with
      | none => (x.1[x.2]?, x.2)
      | some _ => (x.1[x.2]?, x.2 + 1))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programMatchValueOnce
  fill_hole program in source_fun_prop

run_meta expectCalls ``programMatchValueOnce ``programLookup 1

-- Guards the same in a `map` callback, the branches using the index.
example := (by source_fun_prop : HasProgramInO (fun xs : List Bool =>
  (FinVector.finRange xs.length).map fun j =>
    match xs[j.val]? with
    | none => j.val
    | some b => if b then j.val + 1 else 0) _ _ _)

-- Guards the reading of a list entry in a callback of the stack machine's run circuit, with a
-- nested pattern.
example := (by source_fun_prop : HasProgramInO (fun xs : List Bool =>
  (FinVector.finRange xs.length).map fun i =>
    match xs[i.val]? with | some true => i.val | _ => xs.length) _ _ _)

-- Records that a `match` with an equation is translated in the same way.
example := (by source_fun_prop : HasProgramInO (fun x : List Bool × ℕ =>
  match h : x.1[x.2]? with
  | none => x.2
  | some b => if b then x.2 + 1 else 0) _ _ _)

/-- The value is named by hand. -/
def matchNamed (x : Σ n, List (Fin (n + 1))) : ℕ :=
  let y := x.2.head?
  match y with
  | none => x.1
  | some i => i.val + x.1

/-- The value is paired with what the branches use. -/
def matchPaired (x : Σ n, List (Fin (n + 1))) : ℕ :=
  match (x.2.head?, x.1) with
  | (none, n) => n
  | (some i, n) => i.val + n

/-- The branches use only the value. -/
def matchClosed (x : Σ n, List (Fin (n + 1))) : ℕ :=
  match x.2.head? with
  | none => 0
  | some i => i.val

-- Guards the three forms of a `match` on a value whose type depends on the input. `List.head?`
-- has no selected implementation and is unfolded.
example := (by source_fun_prop [matchNamed, List.head?] : HasProgramInO matchNamed _ _ _)
example := (by source_fun_prop [matchPaired, List.head?] : HasProgramInO matchPaired _ _ _)
example := (by source_fun_prop [matchClosed, List.head?] : HasProgramInO matchClosed _ _ _)

-- Guards an entry read with a bound, at an index in `Fin` and in `ℕ`: the views
-- `encode_list_getElem_fin_eq_someValue` and `encode_list_getElem_eq_someValue` read it as an
-- optional value (plan W130).
example := (by source_fun_prop : HasProgramInO (fun xs : List Bool =>
  (FinVector.finRange xs.length).map fun i => if xs[i] then i.val else xs.length) _ _ _)
example := (by source_fun_prop : HasProgramInO (fun xs : List Bool =>
  (FinVector.finRange xs.length).map fun i => if xs[i.val] then i.val else xs.length) _ _ _)

end Match

section DependentIf

/-! An `if h : c then a h else b h` is translated by `HasProgramInO.dite_prop` (plan W129): the
branches are requests on the inputs where they are selected, `{x // c x}` and `{x // ¬c x}`, whose
codes are those of the inputs, so the program is that of the `if` without a proof. -/

-- Guards a branch that needs the proof, as in the update layer of the stack machine's run circuit:
-- the neighbour's wire number exists only within the bound.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ =>
  (FinVector.finRange (x + 2)).map fun p =>
    if h : p.val + 1 < x + 2 then (⟨p.val + 1, h⟩ : Fin (x + 2)) else p) _ _ _)

-- Guards that `dominated` settles a polynomial growth of the same source: it splits the growth's
-- `if h` by its condition.
example : HasProgramIn (fun x : ℕ =>
    (FinVector.finRange (x + 2)).map fun p =>
      if h : p.val + 1 < x + 2 then (⟨p.val + 1, h⟩ : Fin (x + 2)) else p)
    hole(⊢ program) (IsPoly fun x => x) (IsPoly fun x => x) := by
  fill_hole program in source_fun_prop

-- Guards a result type depending on the input.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ =>
  if h : 0 < x then some (⟨0, h⟩ : Fin x) else none) _ _ _)

-- Guards branches that do not use the proof.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  if _h : x.1 < x.2 then x.1 + 1 else x.2) _ _ _)

-- Guards a Boolean condition whose proof is used.
example := (by source_fun_prop : HasProgramInO (fun x : Bool × ℕ =>
  if h : x.1 = true then some (⟨x.1, h⟩ : {b : Bool // b = true}) else none) _ _ _)

-- Guards a nested `if h`, whose inner condition is decided on the input of the outer else-branch.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ =>
  (FinVector.finRange (x + 3)).map fun p =>
    if h : p.val + 2 < x + 3 then (⟨p.val + 2, h⟩ : Fin (x + 3))
    else if h' : p.val + 1 < x + 3 then ⟨p.val + 1, h'⟩ else p) _ _ _)

-- Records a limit: a literal pattern on `ℕ` compiles to `if h : x.1 = 5`, which the search does not
-- reach, as it unfolds a `match` only to find the value it eliminates. The `match` is then composed
-- with its branches as closures, and the search throws while looking for their encoding. Written
-- unfolded (below), the source is translated by `dite_prop` (plan W129); if the search unfolds such
-- a `match`, this example passes.
/-- error: failed to synthesize
  UniqueEncoding Complexity.Tree (ℕ × (Unit → ℕ))

Hint: Additional diagnostic information may be available using the `set_option diagnostics true`
command. -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  match x.1 with | 5 => x.2 | _ => 0) _ _ _)

-- Records the same limit where the branches do not use the input: the search ends without a
-- reason.
/-- error: source translation: no uniform implementation found -/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ =>
  match x with | 5 => 1 | _ => 0) _ _ _)

-- Guards the `match` of the first record unfolded, its motive written out: the then-branch
-- transports `x.2` along the proof of `x.1 = 5`.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ =>
  dite (x.1 = 5) (fun h => Eq.ndrec_symm (motive := fun _ => ℕ) x.2 h) fun _ => 0) _ _ _)

end DependentIf

end ComplexityTest.SourceTranslation.Dependent
