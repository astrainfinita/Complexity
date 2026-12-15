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

-- Records where a value that the body needs is computed. Lean states the proof below about
-- `↑(Fin.last (x.1 + x.2))`, not about a variable `i`, so the body type-checks only with the value:
-- the pair also carries the value's equation, and `i` reads the value as `withProgram`. The two
-- uses of `i` alone read it; the use under the data projection `i.val` is computed again, since
-- reading a projection at default transparency unfolds the marker (plan W105 (2b), W70). Once that
-- path keeps the marker, the program calls `programAdd` once.
theorem hasProgramIn_letValue : HasProgramIn (fun x : ℕ × ℕ =>
      let i : Fin (x.1 + x.2 + 1) := Fin.last (x.1 + x.2)
      ((⟨i.val, by omega⟩ : Fin (x.1 + x.2 + 2)), i, i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValue
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValue ``programAdd 2

-- Records the same in a `map` callback: the callback reads `i` alone from its environment and
-- computes `i.val` again under the data projection, once per element. The program calls
-- `programAdd` once for the value and once in the callback.
theorem hasProgramIn_letValueMap : HasProgramIn (fun x : ℕ × ℕ =>
      let i : Fin (x.1 + x.2 + 1) := Fin.last (x.1 + x.2)
      (List.range x.1).map fun _ => ((⟨i.val, by omega⟩ : Fin (x.1 + x.2 + 2)), i))
    hole(⊢ program) (fun _ => True) (fun _ => True) := by
  abstract_hole program using programLetValueMap
  fill_hole program in source_fun_prop

run_meta expectCalls ``programLetValueMap ``programAdd 2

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

-- Guards a marker that comes to the head only after the source is normalized: both values are
-- needed by the body, and `i.val`, with `i` the marked `Fin.last n`, reduces to the marker of `n`,
-- which is read, not computed again. Without that, the translation stops at `withProgram`.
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

-- Guards that a stated growth is compared without the marker `withProgram`: left in the peak,
-- the marker hides the value from `dominated`, which then fails.
example : HasProgramIn (fun x : ℕ × ℕ =>
    let i : Fin (x.2 + 1) := Fin.last x.2
    ((⟨i.val, by omega⟩ : Fin (x.2 + 2)), i))
    hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLetValueStated
  fill_hole program in source_fun_prop

end Let

end ComplexityTest.SourceTranslation.Dependent
