/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Arithmetic

open Complexity TreeProgram Complexity.TreeProgram.Source
open Complexity.TreeProgram.Source.Internal (HasProgramInO)

namespace ComplexityTest.SourceTranslation.Arithmetic

def add (x : ℕ × ℕ) := x.1 + x.2

example : add ∈ FDTISP .tree (fun n => n ^ 1) (fun n => n ^ 1) := by
  model_fun_prop [add]

def mul (x : ℕ × ℕ) := x.1 * x.2

example : mul ∈ FDTISP .tree (fun n => n ^ 2) (fun n => n ^ 1) := by
  model_fun_prop [mul]

def sub (x : ℕ × ℕ) := x.1 - x.2

example : sub ∈ FDTISP .tree (fun n => n ^ 1) (fun n => n ^ 1) := by
  model_fun_prop [sub]

def less (x : ℕ × ℕ) := decide (x.1 < x.2)

example : less ∈ FDTISP .tree (fun n => n ^ 1) (fun n => n ^ 1) := by
  model_fun_prop [less]

def between (x : ℕ × ℕ × ℕ) := decide (x.2.1 ≤ x.1) && decide (x.1 < x.2.2)

example := (by source_fun_prop [between] : HasProgramInO between _ _ _)

example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => decide (x.1 = x.2)) _ _ _)
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => x.1 == x.2) _ _ _)

def addBelow (x : ℕ × ℕ) := if x.1 < x.2 then x.1 + x.2 else x.1

example := (by source_fun_prop [addBelow] : HasProgramInO addBelow _ _ _)

-- A propositional test retains path-sensitive growth; the unused reverse is not charged.
example : HasProgramInO (fun x : Bool × List Bool => if x.1 = true then x.2.reverse else x.2) hole(⊢ program)
    (fun x => if x.1 then ⌜x⌝ₜ.size else 1) (fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Boolean operations compose through ordinary source syntax.
example := (by source_fun_prop : HasProgramInO (fun x : Bool × Bool × Bool =>
    (x.1 && x.2.1) || (x.2.2 && (x.1 || x.2.1))) _ _ _)

-- The successor by its selected implementation, the program of the addition on `(n, 1)`, with the
-- growth stated by `Nat.hasProgramIn_succ`.
example := (by source_fun_prop : HasProgramInO Nat.succ Nat.programSucc
  (fun n => ⌜n⌝ₜ.size) (fun n => ⌜n⌝ₜ.size))

-- Multiplication and subtraction by their selected implementations, with the growths stated by
-- `hasProgramIn_mul` and `hasProgramIn_sub`.
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => x.1 * x.2) programMul
  (fun x => ⌜x⌝ₜ.size ^ 2) (fun x => ⌜x⌝ₜ.size))
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => x.1 - x.2) programSub
  (fun x => ⌜x⌝ₜ.size) (fun x => ⌜x⌝ₜ.size))

/-! A decision of a relation is computed from the values it compares, by the implementation selected
for the relation on the input's fields. -/

theorem hasProgramIn_ltSwapped : HasProgramIn (fun x : ℕ × ℕ => decide (x.2 < x.1))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLtSwapped
  fill_hole program in source_fun_prop

theorem hasProgramIn_ltConst : HasProgramIn (fun n : ℕ => decide (n < 5))
    hole(⊢ program) IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programLtConst
  fill_hole program in source_fun_prop

theorem hasProgramIn_ltSucc : HasProgramIn (fun x : ℕ × ℕ => decide (x.1 + 1 < x.2))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLtSucc
  fill_hole program in source_fun_prop

theorem hasProgramIn_iteLe : HasProgramIn (fun x : ℕ × ℕ => if x.2 ≤ x.1 then x.1 else x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programIteLe
  fill_hole program in source_fun_prop

open Lean in
/-- Fails unless each program calls the implementation paired with it. -/
def checkCalls (pairs : List (Name × Name)) : CoreM Unit := do
  for (program, callee) in pairs do
    let some value := ((← getEnv).find? program).bind (·.value?)
      | throwError "`{program}` has no value"
    unless value.getUsedConstants.contains callee do
      throwError "`{program}` does not call `{callee}`"

-- Guards that the relation's values in another order, a constant, a computed value and an `if`
-- condition are passed to the implementation selected for `decide (x.1 < x.2)` or
-- `decide (x.1 ≤ x.2)`: each program mentions `programLt` or `programLe`.
run_elab checkCalls [(``programLtSwapped, ``programLt), (``programLtConst, ``programLt),
  (``programLtSucc, ``programLt), (``programIteLe, ``programLe)]

-- Guards that subtraction of one is passed to the implementation selected for `x.1 - x.2`, with no
-- rule of its own (as `Nat.pred` has): the program mentions `programSub`.
theorem hasProgramIn_subOne : HasProgramIn (fun n : ℕ => n - 1) hole(⊢ program)
    IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programSubOne
  fill_hole program in source_fun_prop

run_elab checkCalls [(``programSubOne, ``programSub)]

-- Multiplication and addition of index values in a callback, the form of the wire numbers
-- `k.val * T + j.val` of a circuit simulating a machine (there the indices come from
-- `FinVector.finRange`, whose program needs `List.range` from
-- `Complexity.Tactic.TreeProgram.Library`, not imported here). With the two examples after it,
-- guards that the code of a computed product, difference or sum is bounded by those of its
-- operands (`size_encode_nat_mul_le` and the like, plan W84), so that the growth of a number
-- computed and used again closes. A failure means that `dominated` no longer knows these codes.
example : HasProgramIn (fun x : ℕ × List (Fin 4) => x.2.map fun j => j.val * x.1 + j.val)
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun x : ℕ × ℕ => x.1 * x.2 + x.1) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun x : ℕ × ℕ => x.1 - x.2 + x.1) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards that the values compared are the arguments as written, here computed ones: the program of
-- `decide (x.1 ≤ x.2)` runs on `(x.1.2, x.2 + x.1.1)`, which the growth states, and `x.2 + x.1.1`
-- is computed by `programAdd`. A different input or composition leaves a comparison that
-- `(disch := fail)` does not close.
theorem hasProgramInO_leComputed :
    HasProgramInO (fun x : (ℕ × ℕ) × ℕ => decide (x.1.2 ≤ x.2 + x.1.1)) hole(⊢ program)
    (fun x => 1 + (1 + ⌜(x.2, x.1.1)⌝ₜ.size + 1) + ⌜(x.1.2, x.2 + x.1.1)⌝ₜ.size)
    (fun x => max (max ⌜x⌝ₜ.size (max (max ⌜x⌝ₜ.size ⌜(x.2, x.1.1)⌝ₜ.size)
      ⌜(x.1.2, x.2 + x.1.1)⌝ₜ.size)) ⌜(x.1.2, x.2 + x.1.1)⌝ₜ.size) := by
  abstract_hole program using programLeComputed
  fill_hole program in source_fun_prop (disch := fail)

run_elab checkCalls [(``programLeComputed, ``programLe), (``programLeComputed, ``programAdd)]

-- Guards that addition of one is an addition of the values as written: `n + 1 + 1 + 1` is three
-- additions, on `(n, 1)`, `(n + 1, 1)` and `(n + 1 + 1, 1)`, which the growth states. A failure
-- means that the chain is folded, as with the implementation of `n + 1` in the section below.
example : HasProgramInO (fun n : ℕ => n + 1 + 1 + 1) hole(⊢ program)
    (fun n => 1 + ⌜(n, 1)⌝ₜ.size + (1 + 1) + ⌜(n + 1, 1)⌝ₜ.size + (1 + 1) +
      ⌜(n + 1 + 1, 1)⌝ₜ.size)
    (fun n => max (max (max (max (max ⌜n⌝ₜ.size ⌜(n, 1)⌝ₜ.size) (max 1 ⌜(n + 1, 1)⌝ₜ.size))
      ⌜(n + 1, 1)⌝ₜ.size) (max 1 ⌜(n + 1 + 1, 1)⌝ₜ.size)) ⌜(n + 1 + 1, 1)⌝ₜ.size) := by
  fill_hole program in source_fun_prop (disch := fail)

-- Guards that the implementation selected for `Nat.succ` is not used for `+ 1`, the candidates
-- being found by the head of the request: in `(x.1 + 1, x.2.succ)`, `x.1 + 1` is computed by
-- `programAdd` and `x.2.succ` by `Nat.programSucc`.
theorem hasProgramIn_addOneSucc : HasProgramIn (fun x : ℕ × ℕ => (x.1 + 1, x.2.succ))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddOneSucc
  fill_hole program in source_fun_prop

run_elab checkCalls [(``programAddOneSucc, ``programAdd), (``programAddOneSucc, ``Nat.programSucc)]

-- Records the present state, not a decision: a chain of `Nat.succ` is folded, `n.succ.succ.succ`
-- being the addition on `(n, 2)` followed by `Nat.programSucc`, as the growth states. The unifier
-- solves `Nat.succ ?n =?= n.succ.succ.succ` as an equation of offsets, `?n := n + 2`, as it does
-- for the implementation of `n + 1` in the section below. A failure means that the chain is no
-- longer folded.
example : HasProgramInO (fun n : ℕ => n.succ.succ.succ) hole(⊢ program)
    (fun n => 1 + ⌜(n, 2)⌝ₜ.size + ⌜n + 2⌝ₜ.size)
    (fun n => max (max ⌜n⌝ₜ.size ⌜(n, 2)⌝ₜ.size) ⌜n + 2⌝ₜ.size) := by
  fill_hole program in source_fun_prop (disch := fail)

/-! A selected implementation of `n + 1` of its own, registered only in this section: the order of
the candidates, and the folding of a chain of `+ 1` that it causes. -/

section AddOne

/-- Addition of one by the program of the addition; its growth is stated once here. -/
theorem hasProgramIn_addOne :
    HasProgramIn (fun n : ℕ => n + 1) hole(⊢ program) IsO(fun n => ⌜n⌝ₜ.size)
      IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programAddOne
  fill_hole program in source_fun_prop

attribute [local program] hasProgramIn_addOne

-- `n + 1` by this implementation, with the growth stated by `hasProgramIn_addOne`.
example := (by source_fun_prop : HasProgramInO (fun n : ℕ => n + 1) programAddOne
  (fun n => ⌜n⌝ₜ.size) (fun n => ⌜n⌝ₜ.size))

theorem hasProgramIn_letOne : HasProgramIn (fun x : ℕ × ℕ => let y := 1; x.1 + y) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLetOne
  fill_hole program in source_fun_prop

theorem hasProgramIn_fstAddOne : HasProgramIn (fun x : ℕ × ℕ => x.1 + 1) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFstAddOne
  fill_hole program in source_fun_prop

-- Guards the order of the candidates, that of instance search: both `n + 1` and `x.1 + x.2` match
-- `x.1 + 1`, and the more specific one, reached through the key `1` rather than a variable, is
-- tried first, so the program calls `programAddOne` and not `programAdd` on `(x.1, 1)`. (The
-- example of `n + 1` above does not tell them apart: `programAddOne` is itself that composition.)
-- A variable bound by `let` is compared through its value: `x.1 + y` with `y := 1` also uses the
-- implementation of `n + 1`, and the composed implementation is related to the request by an
-- auxiliary theorem in which `y` is replaced by its value (`typedSourceProof`).
run_elab checkCalls [(``programFstAddOne, ``programAddOne), (``programLetOne, ``programAddOne)]

-- Records the present state, not a decision: with this implementation `n + 1 + 1 + 1` is the
-- addition on `(n, 2)` followed by this implementation, as the growth states, not the three
-- additions above. The pattern `?n + 1` is tried first, and the unifier solves
-- `?n + 1 =?= n + 1 + 1 + 1` as an equation of offsets, `?n := n + 2`
-- (`Meta.Config.offsetCnstrs`, on by default); `n + 2` ends in `2`, so it is computed by the
-- addition. A failure means that this implementation no longer folds the chain.
example : HasProgramInO (fun n : ℕ => n + 1 + 1 + 1) hole(⊢ program)
    (fun n => 1 + ⌜(n, 2)⌝ₜ.size + ⌜n + 2⌝ₜ.size)
    (fun n => max (max ⌜n⌝ₜ.size ⌜(n, 2)⌝ₜ.size) ⌜n + 2⌝ₜ.size) := by
  fill_hole program in source_fun_prop (disch := fail)

end AddOne

/-- A relation decided by an instance. -/
def isZero (n : ℕ) : Prop := n = 0

instance : DecidablePred isZero := fun n => decidable_of_iff (n == 0) (by simp [isZero])

theorem hasProgramIn_isZero : HasProgramIn (fun n : ℕ => decide (isZero n)) hole(⊢ program)
    IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programIsZero
  have h (n : ℕ) : decide (isZero n) = (n == 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    simp [isZero]
  fill_hole program in source_fun_prop [h]

section
attribute [local program] hasProgramIn_isZero

theorem hasProgramIn_isZeroSucc : HasProgramIn (fun x : ℕ × ℕ => decide (isZero (x.1 + 1)))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programIsZeroSucc
  fill_hole program in source_fun_prop

-- Guards that a user's relation with a selected implementation is used on a computed value.
run_elab checkCalls [(``programIsZeroSucc, ``programIsZero)]

end

-- Guards that a decision of a local predicate is computed from the value it is applied to, by the
-- local implementation of the predicate's decision.
example {p : ℕ → Prop} [DecidablePred p] {q : Value → Code Value} {t s : ℕ → ℕ}
    (h : HasProgramInO (fun n => decide (p n)) q t s) :=
  (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => decide (p (x.1 + 1))) _ _ _)

/-! A decision of a negation, conjunction, disjunction or equivalence is computed by the Boolean
operation on the decisions (the views `encode_decide_not`, `encode_decide_and`, `encode_decide_or`
and `encode_decide_iff`). -/

theorem hasProgramIn_ne : HasProgramIn (fun x : ℕ × ℕ => decide (x.1 ≠ x.2))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programNe
  fill_hole program in source_fun_prop

theorem hasProgramIn_iteAnd :
    HasProgramIn (fun x : ℕ × ℕ × ℕ => if x.1 < x.2.1 ∧ x.2.1 < x.2.2 then x.1 else x.2.2)
      hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programIteAnd
  fill_hole program in source_fun_prop

theorem hasProgramIn_ltOrEq : HasProgramIn (fun x : ℕ × ℕ => decide (x.1 < x.2 ∨ x.1 = 0))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLtOrEq
  fill_hole program in source_fun_prop

theorem hasProgramIn_ltIffEq : HasProgramIn (fun x : ℕ × ℕ => decide (x.1 < x.2 ↔ x.2 = 0))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLtIffEq
  fill_hole program in source_fun_prop

-- Guards the views: without them these sources are rejected (`decide` needs a selected
-- implementation); with them each program calls the Boolean operation on the decisions.
run_elab checkCalls [(``programNe, ``Bool.programNot), (``programNe, ``programBeq),
  (``programIteAnd, ``programBoolAnd), (``programIteAnd, ``programLt),
  (``programLtOrEq, ``programBoolOr), (``programLtIffEq, ``programBoolBeq)]

/-! Comparisons of indices are computed on their values (the views `encode_decide_fin_lt`,
`encode_decide_fin_le`, `encode_decide_fin_eq` and `encode_fin_beq`), also where the bound of the
indices is in the input. -/

theorem hasProgramIn_finLt : HasProgramIn (fun x : Fin 3 × Fin 3 => decide (x.1 < x.2))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinLt
  fill_hole program in source_fun_prop

theorem hasProgramIn_finIteLe :
    HasProgramIn (fun x : Fin 3 × Fin 3 => if x.1 ≤ x.2 then x.1 else x.2) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinIteLe
  fill_hole program in source_fun_prop

-- The source `==` on indices (plan W107).
theorem hasProgramIn_finBeq : HasProgramIn (fun x : Fin 3 × Fin 3 => x.1 == x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinBeq
  fill_hole program in source_fun_prop

theorem hasProgramIn_finBeqAnd :
    HasProgramIn (fun x : (Fin 3 × Fin 3) × Bool => (x.1.1 == x.1.2) && x.2) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinBeqAnd
  fill_hole program in source_fun_prop

theorem hasProgramIn_sigmaFinLt :
    HasProgramIn (fun x : Σ n, Fin n × Fin n => decide (x.2.1 < x.2.2)) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSigmaFinLt
  fill_hole program in source_fun_prop

theorem hasProgramIn_sigmaFinBeq : HasProgramIn (fun x : Σ n, Fin n × Fin n => x.2.1 == x.2.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSigmaFinBeq
  fill_hole program in source_fun_prop

-- Guards that comparisons of indices, at a fixed bound and with the bound in the input, as the
-- source, as a call and as an `if` condition, use the implementations on ℕ.
run_elab checkCalls [(``programFinLt, ``programLt), (``programFinIteLe, ``programLe),
  (``programFinBeq, ``programBeq), (``programFinBeqAnd, ``programBeq),
  (``programSigmaFinLt, ``programLt), (``programSigmaFinBeq, ``programBeq)]

theorem hasProgramIn_finLtLocal {n : ℕ} :
    HasProgramIn (fun x : Fin n × Fin n => decide (x.1 < x.2)) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinLtLocal
  fill_hole program in source_fun_prop

section
attribute [local program] hasProgramIn_finLtLocal

theorem hasProgramIn_finLtLocalSwapped :
    HasProgramIn (fun x : Fin 3 × Fin 3 => decide (x.2 < x.1)) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFinLtLocalSwapped
  fill_hole program in source_fun_prop

-- Guards that an implementation selected for `decide (x.1 < x.2)` on indices is used for the
-- comparison in the other order: it is found by the pattern of its source before the view
-- `encode_decide_fin_lt`, which would compute the comparison on the values with `programLt`.
run_elab checkCalls [(``programFinLtLocalSwapped, ``programFinLtLocal)]

end

/-! `max` and `min` on ℕ. The call of `max` is translated as well, but its growth is not proved
by `dominated`, which takes the `max` inside the code of the result for a maximum of the bound;
`max` is therefore checked as the source itself. The peak of the call of `min` is stated with the
code of the result, which `dominated` does not bound by the input's code. -/

theorem hasProgramIn_maxSource : HasProgramIn (fun x : ℕ × ℕ => max x.1 x.2) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMaxSource
  fill_hole program in source_fun_prop

theorem hasProgramIn_minCall :
    HasProgramIn (fun x : (ℕ × ℕ) × Bool => (min x.1.1 x.1.2, x.2)) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size + ⌜(min x.1.1 x.1.2, x.2)⌝ₜ.size) := by
  abstract_hole program using programMinCall
  fill_hole program in source_fun_prop

-- Guards the registrations `hasProgramIn_max` and `hasProgramIn_min`.
run_elab checkCalls [(``programMaxSource, ``programMax), (``programMinCall, ``programMin)]

theorem hasProgramIn_maxNested :
    HasProgramIn (fun x : ℕ × ℕ × ℕ => max x.1 (max x.2.1 x.2.2)) hole(⊢ program)
      (fun _ => True) (fun _ => True) := by
  abstract_hole program using programMaxNested
  fill_hole program in source_fun_prop [Nat.max_def]

-- Guards that a listed equation is used at every call it matches, also at the nested one and at
-- those in its own right-hand side: each `max` is rewritten by `Nat.max_def`, so the program does
-- not call `programMax`, the implementation selected for `max`.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programMaxNested).bind (·.value?)
    | throwError "`programMaxNested` has no value"
  if program.getUsedConstants.contains ``programMax then
    throwError "`programMaxNested` calls `programMax`"

namespace ListedMethod

@[tree_encoding]
structure Pt where
  x : ℕ
  y : ℕ

instance : BEq Pt := ⟨fun p q => p.x == q.x && p.y == q.y⟩

-- Guards a class method listed by its notation: `(· == ·)` unfolds `==` at every instance, on `Pt`
-- to the field of its instance and on ℕ in that field to `decide (a = b)`, which has a selected
-- implementation.
example := (by source_fun_prop [(· == ·)] : HasProgramInO (fun x : Pt × Pt => x.1 == x.2) _ _ _)

end ListedMethod

/-! A selected implementation is found by the keys of the pattern of its source and compared with
the request at instance transparency, as instance search finds and compares an instance: a
definition that the request uses is not unfolded unless it is reducible or an instance, and a class
method applied to an instance may be unfolded to the instance's field. These requests meet the
implementations of `decide (x.1 ≤ x.2)`, `decide (x.1 = x.2)`, `decide (x.1 < x.2)` and
`x.1 == x.2` selected above, which would be unified with them at default transparency. The same
holds for a function with one program at every type applied at an argument whose type depends on
the input (`++` below). -/

namespace SelectedComparison

/-- `≤`, hidden behind an irreducible definition. -/
@[irreducible] def myLeI (a b : ℕ) : Prop := a ≤ b

instance : DecidableRel myLeI := fun a b => by unfold myLeI; exact Nat.decLe a b

-- Guards that the implementation of `decide (x.1 ≤ x.2)` is not used for a relation that is `≤`
-- only behind a definition.
/--
error: source translation: `decide` needs a selected implementation (register one with `[program]`, or list `decide` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => decide (myLeI x.1 x.2)) _ _ _)

set_option warn.classDefReducibility false in
/-- The decidable-equality `==` on ℕ, given by an ordinary definition rather than an instance. -/
def instD : BEq ℕ := instBEqOfDecidableEq

-- Guards that the implementation of `==` on ℕ is not used for `==` with an instance given by an
-- ordinary definition, where it is called and as the source itself.
/--
error: source translation: `BEq.beq` at `BEq ℕ` needs a selected implementation (register one with `[program]`, or list `BEq.beq` or an equation for it in `source_fun_prop [...]`)
source path: fun x => x.1.1 == x.1.2 && x.2 → fun x => (x.1.1 == x.1.2, x.2) → fun x => x.1.1 == x.1.2
-/
#guard_msgs in
example := (by source_fun_prop :
  HasProgramInO (fun x : (ℕ × ℕ) × Bool => (@BEq.beq ℕ instD x.1.1 x.1.2) && x.2) _ _ _)

/--
error: source translation: `BEq.beq` at `BEq ℕ` needs a selected implementation (register one with `[program]`, or list `BEq.beq` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => @BEq.beq ℕ instD x.1 x.2) _ _ _)

-- Guards that a local implementation of `decide (x.1 ≤ x.2)` is not used for the relation behind an
-- irreducible definition: local certificates are not filtered by keys, as local instances are not,
-- but the comparison at instance transparency does not unfold `myLeI`.
/--
error: source translation: `decide` needs a selected implementation (register one with `[program]`, or list `decide` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example {q : Value → Code Value} {t s : ℕ × ℕ → ℕ}
    (h : HasProgramInO (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) q t s) :
    HasProgramInO (fun x : ℕ × ℕ => decide (myLeI x.1 x.2)) q t s := by
  source_fun_prop

/-- Equality behind a definition, decided by the instance of equality. -/
def sameN (a b : ℕ) : Prop := a = b

instance : DecidableRel sameN := fun a b => Nat.decEq a b

/-- `<` behind a definition, decided by the instance of `<`. -/
def myLtD (a b : ℕ) : Prop := a < b

instance : DecidableRel myLtD := fun a b => Nat.decLt a b

-- Guards that a relation behind an ordinary definition is not decided by the implementation of the
-- relation it unfolds to, though its instance is the standard one: the keys of the patterns differ
-- (`sameN` against `=`), while comparing the decisions at instance transparency alone would reduce
-- both to the same Boolean computation (`Nat.beq`, `Nat.ble`). The user selects an implementation
-- for `decide (sameN x.1 x.2)`, as below.
/--
error: source translation: `decide` needs a selected implementation (register one with `[program]`, or list `decide` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => decide (sameN x.1 x.2)) _ _ _)

/--
error: source translation: `decide` needs a selected implementation (register one with `[program]`, or list `decide` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : ℕ × ℕ => decide (myLtD x.1 x.2)) _ _ _)

theorem hasProgramIn_sameN : HasProgramIn (fun x : ℕ × ℕ => decide (sameN x.1 x.2))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSameN
  have h (x : ℕ × ℕ) : decide (sameN x.1 x.2) = decide (x.1 = x.2) := by simp [sameN]
  fill_hole program in source_fun_prop [h]

/-- `≤` with its decision given through the linear order of ℕ. -/
theorem hasProgramIn_leOrder :
    HasProgramIn (fun x : ℕ × ℕ => @decide (x.1 ≤ x.2) (LinearOrder.toDecidableLE x.1 x.2))
      hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLeOrder
  fill_hole program in source_fun_prop

theorem hasProgramIn_geSwapped : HasProgramIn (fun x : ℕ × ℕ => decide (x.2 ≥ x.1))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programGeSwapped
  fill_hole program in source_fun_prop

-- Records that a local implementation of `decide (x.1 = x.2)` is used for `decide (sameN x.1 x.2)`,
-- unlike the selected implementation of `decide (x.1 = x.2)` above: at instance transparency both
-- decisions reduce to the same Boolean computation. Local certificates, like local instances, are
-- not filtered by keys, but the test guards the result, not that: a local certificate found by the
-- head of its source (`decide`), as a local rule is, is compared at instance transparency as well
-- and used in the same way.
example {q : Value → Code Value} {t s : ℕ × ℕ → ℕ}
    (h : HasProgramInO (fun x : ℕ × ℕ => decide (x.1 = x.2)) q t s) :
    HasProgramInO (fun x : ℕ × ℕ => decide (sameN x.1 x.2)) q t s := by
  source_fun_prop

-- Guards the order of local certificates, that of local instances: the later one is tried first,
-- whatever its specificity. Both match `g y.1 1`; the growth is that of the later `h₂`, on
-- `(y.1, 1)`, and `(disch := fail)` closes no comparison.
example (g : ℕ → ℕ → ℕ) (p₁ p₂ : Value → Code Value) (t₁ s₁ : ℕ → ℕ) (t₂ s₂ : ℕ × ℕ → ℕ)
    (_h₁ : HasProgramInO (fun n : ℕ => g n 1) p₁ t₁ s₁)
    (h₂ : HasProgramInO (fun x : ℕ × ℕ => g x.1 x.2) p₂ t₂ s₂) :=
  (by source_fun_prop (disch := fail) : HasProgramInO (fun y : ℕ × ℕ => g y.1 1) _
    (fun y => 1 + t₂ (y.1, 1)) (fun y => max ⌜y⌝ₜ.size (s₂ (y.1, 1))))

-- Guards that an instance written differently (equal at instance transparency) and reducible
-- notation (`≥`) use the implementation of `decide (x.1 ≤ x.2)`; the selected
-- `decide (sameN x.1 x.2)` uses that of equality.
run_elab checkCalls [(``programLeOrder, ``programLe), (``programGeSwapped, ``programLe),
  (``programSameN, ``programBeq)]

set_option warn.classDefReducibility false in
/-- `++` on lists, given by an ordinary definition rather than an instance. -/
def appD {α : Type} : HAppend (List α) (List α) (List α) := instHAppendOfAppend

-- Guards that the program of `++` at every type is not used for `++` with an instance given by an
-- ordinary definition where the lists' type depends on the input, as on lists of ℕ.
/--
error: source translation: `HAppend.hAppend` needs a selected implementation with the index in its input: the type of its argument depends on the input here, and an implementation at each fixed index does not apply (register one with `[program]`, or list `HAppend.hAppend` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO
  (fun x : Σ n, List (Fin n) × List (Fin n) => @HAppend.hAppend _ _ _ appD x.2.1 x.2.2) _ _ _)

/--
error: source translation: `HAppend.hAppend` at `HAppend (List ℕ) (List ℕ) (List ℕ)` needs a selected implementation (register one with `[program]`, or list `HAppend.hAppend` or an equation for it in `source_fun_prop [...]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO
  (fun x : List ℕ × List ℕ => @HAppend.hAppend _ _ _ appD x.1 x.2) _ _ _)

/-- Adds the second field of a pair to its first field. -/
def addSnd (p : ℕ × ℕ) (n : ℕ) : ℕ := p.1 + n

theorem hasProgramIn_addSndSelf : HasProgramIn (fun x : ℕ × ℕ => addSnd x x.2) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddSndSelf
  fill_hole program in source_fun_prop [addSnd]

section
attribute [local program] hasProgramIn_addSndSelf

theorem hasProgramIn_addSndNested :
    HasProgramIn (fun y : (ℕ × ℕ) × Bool => (addSnd y.1 y.1.2, y.2)) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size + ⌜(addSnd x.1 x.1.2, x.2)⌝ₜ.size) := by
  abstract_hole program using programAddSndNested
  fill_hole program in source_fun_prop

-- Guards a source using a path of its input and a projection of that path: in the pattern the
-- projection is written through the path's variable (`addSnd ?p ?p.2`), so the implementation
-- applies where the second argument is written as that projection of the first. Where it is only
-- equal to it, as in `addSnd (y.2, y.1) y.1`, the keys differ and the implementation is not used.
run_elab checkCalls [(``programAddSndNested, ``programAddSndSelf)]

/--
error: source translation: `addSnd` needs a selected implementation (register one with `[program]`, or unfold it with `source_fun_prop [addSnd]`)
source path: fun y => (addSnd y.1 y.2, y.2) → fun x => addSnd x.1 x.2
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO
  (fun y : (ℕ × ℕ) × ℕ => (addSnd y.1 y.2, y.2)) _ _ _)

end

/-- The sum of a pair's components, a function of one argument that is a pair. -/
def addPair (p : ℕ × ℕ) : ℕ := p.1 + p.2

theorem hasProgramIn_addPair : HasProgramIn (fun x : ℕ × ℕ => addPair x) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddPair
  fill_hole program in source_fun_prop [addPair]

/-- The implementation of `addPair`, stated on the pair rebuilt from its components. -/
theorem hasProgramIn_addPairMk :
    HasProgramIn (fun x : ℕ × ℕ => addPair (x.1, x.2)) programAddPair
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) :=
  hasProgramIn_addPair

section
attribute [local program] hasProgramIn_addPairMk

theorem hasProgramIn_addPairBuilt :
    HasProgramIn (fun y : ℕ × ℕ × ℕ => (addPair (y.2.2, y.1), y.1)) hole(⊢ program)
      IsO(fun y => ⌜y⌝ₜ.size) IsO(fun y => ⌜y⌝ₜ.size + ⌜(addPair (y.2.2, y.1), y.1)⌝ₜ.size) := by
  abstract_hole program using programAddPairBuilt
  fill_hole program in source_fun_prop

-- Records the present state: registered only as `fun x => addPair (x.1, x.2)`, the implementation
-- has the pattern `addPair (?a, ?b)`, so it is used for a call on a pair built there, but not for
-- `addPair` applied to a pair value, here a component of the input. Instance search behaves the
-- same: an instance stated on `C (a, b)` is not found for `C p`. (`addPair` is called inside a pair
-- here, from when a source that was `addPair` on a projection was unfolded without being listed.)
run_elab checkCalls [(``programAddPairBuilt, ``programAddPair)]

/--
error: source translation: `addPair` needs a selected implementation (register one with `[program]`, or unfold it with `source_fun_prop [addPair]`)
source path: fun y => (addPair y.1, y.2) → fun x => addPair x.1
-/
#guard_msgs in
example := (by source_fun_prop :
  HasProgramInO (fun y : (ℕ × ℕ) × Bool => (addPair y.1, y.2)) _ _ _)

end

@[tree_encoding]
structure Foo where
  a : ℕ
  b : ℕ

/-- `==` on `Foo` comparing `a`. -/
@[reducible] def fooBeq₁ : BEq Foo := ⟨fun x y => x.a == y.a⟩

/-- `==` on `Foo` comparing `a`, with the arguments in the other order. -/
@[reducible] def fooBeq₂ : BEq Foo := ⟨fun x y => y.a == x.a⟩

/-- `==` on `Foo` comparing `b`, another function than `fooBeq₁`. -/
@[reducible] def fooBeq₃ : BEq Foo := ⟨fun x y => x.b == y.b⟩

theorem hasProgramIn_fooBeq₁ : HasProgramIn (fun x : Foo × Foo => @BEq.beq Foo fooBeq₁ x.1 x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFooBeq₁
  have h (x : Foo × Foo) : @BEq.beq Foo fooBeq₁ x.1 x.2 = (x.1.a == x.2.a) := rfl
  fill_hole program in source_fun_prop [h]

section
attribute [local program] hasProgramIn_fooBeq₁

theorem hasProgramIn_fooBeq₂Call :
    HasProgramIn (fun x : (Foo × Foo) × Bool => @BEq.beq Foo fooBeq₂ x.1.1 x.1.2 && x.2)
      hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programFooBeq₂Call
  fill_hole program in source_fun_prop

-- Guards that the comparison is that of instance search also where the instances differ:
-- `fooBeq₂` is not equal to `fooBeq₁`, but at instance transparency `==` with either is unfolded
-- to its field, and the fields agree with the arguments exchanged; so the implementation selected
-- for `fooBeq₁` is used, on `(x.1.2, x.1.1)`. Instance search solves the corresponding goal in the
-- same way, from an instance stated at `fooBeq₁`.
run_elab checkCalls [(``programFooBeq₂Call, ``programFooBeq₁)]

-- Guards the converse: the comparison at instance transparency does not relate instances whose
-- fields differ. `fooBeq₃` compares `b`, so the implementation selected for `fooBeq₁` is not used
-- for it, and `==` with `fooBeq₃` needs a selected implementation of its own.
/-- error: source translation: `BEq.beq` at `BEq Foo` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO
  (fun x : (Foo × Foo) × Bool => @BEq.beq Foo fooBeq₃ x.1.1 x.1.2 && x.2) _ _ _)

end

@[tree_encoding]
structure P where
  a : ℕ
  b : ℕ

theorem hasProgramIn_pAdd : HasProgramIn (fun y : P => y.a + y.b) hole(⊢ program)
    IsO(fun y => ⌜y⌝ₜ.size) IsO(fun y => ⌜y⌝ₜ.size) := by
  abstract_hole program using programPAdd
  fill_hole program in source_fun_prop

theorem hasProgramIn_pLt : HasProgramIn (fun y : P => decide (y.a < y.b)) hole(⊢ program)
    IsO(fun y => ⌜y⌝ₜ.size) IsO(fun y => ⌜y⌝ₜ.size) := by
  abstract_hole program using programPLt
  fill_hole program in source_fun_prop

theorem hasProgramIn_pBeq : HasProgramIn (fun y : P => y.a == y.b) hole(⊢ program)
    IsO(fun y => ⌜y⌝ₜ.size) IsO(fun y => ⌜y⌝ₜ.size) := by
  abstract_hole program using programPBeq
  fill_hole program in source_fun_prop

theorem hasProgramIn_sigmaConstAdd : HasProgramIn (fun y : (_ : ℕ) × ℕ => y.1 + y.2)
    hole(⊢ program) IsO(fun y => ⌜y⌝ₜ.size) IsO(fun y => ⌜y⌝ₜ.size) := by
  abstract_hole program using programSigmaConstAdd
  fill_hole program in source_fun_prop

@[tree_encoding]
structure State where
  i : ℕ
  acc : ℕ

theorem hasProgramIn_stateStep :
    HasProgramIn (fun s : State => ({ i := s.i + 1, acc := s.i + s.acc } : State)) hole(⊢ program)
      IsO(fun s => ⌜s⌝ₜ.size)
      IsO(fun s => ⌜s⌝ₜ.size + ⌜({ i := s.i + 1, acc := s.i + s.acc } : State)⌝ₜ.size) := by
  abstract_hole program using programStateStep
  fill_hole program in source_fun_prop

-- Guards inputs that are not the input type of the implementation though their fields have the
-- same positions, a structure and a dependent pair over a constant family: the implementations
-- of `x.1 + x.2`, `decide (x.1 < x.2)` and `x.1 == x.2` on `ℕ × ℕ` apply after the fields are
-- paired, since `(y.a, y.b)` is not `y` itself; also in a step of a loop state.
run_elab checkCalls [(``programPAdd, ``programAdd), (``programPLt, ``programLt),
  (``programPBeq, ``programBeq), (``programSigmaConstAdd, ``programAdd),
  (``programStateStep, ``programAdd)]

/-- The sum of a pair's components, a reducible alias of `x.1 + x.2`. -/
@[reducible] def myAddR (p : ℕ × ℕ) : ℕ := p.1 + p.2

-- Guards that a candidate chosen by its pattern has only its own hypotheses searched (plan W119):
-- the implementation of `x.1 + x.2` matches `y.a + y.b` through the pair `(y.a, y.b)`, and its
-- source is not searched again, where the local `_h`, stated on a reducible alias of that source,
-- would be found first. So the program is `programPAdd`, not one running `qL`.
example (qL : Value → Code Value) (tL sL : ℕ × ℕ → ℕ)
    (_h : HasProgramInO (fun x : ℕ × ℕ => myAddR x) qL tL sL) :=
  (by source_fun_prop : HasProgramInO (fun y : P => y.a + y.b) programPAdd _ _)

/-! The views are not yet compared in this way (W112): a view is matched at default transparency,
so where a request is computed through a view, an instance given by an ordinary definition is seen
through, unlike for the selected implementations above. -/

set_option warn.classDefReducibility false in
/-- `==` on `Fin 3`, given by an ordinary definition rather than an instance. -/
def finBEqD : BEq (Fin 3) := instBEqOfDecidableEq

set_option warn.classDefReducibility false in
/-- `<` on `Fin 3`, decided by an ordinary definition rather than an instance. -/
def finDecLtD : DecidableRel (α := Fin 3) (· < ·) := fun a b => Fin.decLt a b

set_option warn.classDefReducibility false in
/-- The decision of a negation, given by an ordinary definition rather than an instance. -/
def notDecD (p : Prop) [Decidable p] : Decidable ¬p := instDecidableNot

-- Records the present state, not a decision: these are translated through the views
-- `encode_fin_beq`, `encode_decide_fin_lt` and `encode_decide_not`, whose instances are matched at
-- default transparency. Once views are compared as the selected implementations are, they are
-- rejected like `instD` above, and these become guards of the messages.
example := (by source_fun_prop : HasProgramInO
  (fun x : (Fin 3 × Fin 3) × Bool => (@BEq.beq (Fin 3) finBEqD x.1.1 x.1.2) && x.2) _ _ _)

example := (by source_fun_prop :
  HasProgramInO (fun x : Fin 3 × Fin 3 => @decide (x.1 < x.2) (finDecLtD x.1 x.2)) _ _ _)

example := (by source_fun_prop :
  HasProgramInO (fun x : ℕ × ℕ => @decide (¬ x.1 < x.2) (notDecD _)) _ _ _)

end SelectedComparison

end ComplexityTest.SourceTranslation.Arithmetic
