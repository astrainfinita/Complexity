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

-- Records a remaining path of plan W70: a called definition under a data projection is still
-- unfolded, so this call translates without a selected implementation of `shiftOf`. Once that
-- path is closed, this example is rejected like the one for `lenOf` above.
example := (by source_fun_prop :
  HasProgramInO (fun x : (Σ n, Fin n) × ℕ => (shiftOf x.1.2).val + x.2) _ _ _)

/-- A point, whose `+` has no selected implementation. -/
@[tree_encoding]
structure Pt where
  x : ℕ
  y : ℕ

instance : Add Pt := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩

-- Records the same remaining path of plan W70 for a class method: `getFunctionData?` and
-- `normalizeProjections` read a data projection at default transparency, so under `.x` the `+` of
-- `Pt` is unfolded through its instance and this source translates by the program of `+` on ℕ.
-- Called without a projection, the same `+` is rejected (below). Once that path is closed, the
-- first example is rejected like the second.
theorem hasProgramIn_addPtX : HasProgramIn (fun x : Pt × Pt => (x.1 + x.2).x) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddPtX
  fill_hole program in source_fun_prop

-- The program is that of `+` on ℕ.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programAddPtX).bind (·.value?)
    | throwError "`programAddPtX` has no value"
  unless program.getUsedConstants.contains ``programAdd do
    throwError "`programAddPtX` does not call `programAdd`"

/-- error: source translation: `HAdd.hAdd` at `HAdd Pt Pt Pt` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Pt × Pt) × Bool => (x.1.1 + x.1.2, x.2)) _ _ _)

-- Pure environment extraction must not reproduce itself as a subgoal.
open Lean in
run_elab do
  let fn ← Elab.Term.elabTerm (← `(fun p :
      Σ x : (Σ n, (Fin n → Nat) × List (Fin n)), Fin x.1 =>
    (⟨p.1.1, p.1.2.1, p.2⟩ : Σ n, (Fin n → Nat) × Fin n))) none
  if (← Environment.decomposition? fn).isSome then
    throwError "environment decomposition made no progress"

end ComplexityTest.SourceTranslation.Dependent
