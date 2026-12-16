/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Tactic.TreeProgram.TailRecursion

/-! # Source specifications for binary natural-number operations -/

@[expose] public section

open Complexity TreeProgram
namespace Complexity.TreeProgram.Source

open Internal (HasProgramInO)

-- Binary operations reuse the source-loop compiler and the existing carry implementation.
theorem _root_.Nat.hasProgramIn_bits :
    HasProgramIn Nat.bits (fun v => pure v) IsO(fun _ => 0) IsO(fun _ => 0) :=
  HasProgramInO.toHasProgramIn <| .of_encode (g := id) (fun _ => rfl) HasProgramInO.identity

/-- Whether the lowest remaining bit is `false`, so that the borrow of the decrement passes it. -/
def borrowContinues (x : List Bool × List Bool) : Bool :=
  match x.1 with | false :: _ => true | _ => false

/-- Pass the lowest remaining bit, which the borrow turns into `true` in the reversed
accumulator. -/
def borrowStep (x : List Bool × List Bool) : List Bool × List Bool :=
  match x.1 with | _ :: xs => (xs, true :: x.2) | [] => x

/-- End the decrement loop: the accumulated bits followed by the decrement of the remaining bits,
which are empty or start with `true`. -/
def borrowFinish (x : List Bool × List Bool) : List Bool :=
  x.2.reverse ++ match x.1 with
    | true :: xs => if xs.isEmpty then [] else false :: xs
    | _ => []

theorem hasProgramIn_borrowContinues :
    HasProgramIn borrowContinues hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBorrowContinues
  fill_hole program in source_fun_prop [borrowContinues]

theorem hasProgramIn_borrowStep :
    HasProgramIn borrowStep hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBorrowStep
  fill_hole program in source_fun_prop [borrowStep]

/-- The decrement loop as a source function: the reversed accumulator followed by the decrement of
the remaining bits; `BitList.decrement` is the case of an empty accumulator. -/
def borrow (x : List Bool × List Bool) := x.2.reverse ++ BitList.decrement x.1

theorem hasProgramIn_borrowFinish :
    HasProgramIn borrowFinish hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBorrowFinish
  fill_hole program in source_fun_prop [borrowFinish]


attribute [local program] hasProgramIn_borrowContinues hasProgramIn_borrowStep
  hasProgramIn_borrowFinish

/-- The invariant of the decrement loop: a reached state holds no more bits than the input. -/
def borrowInvariant (x y : List Bool × List Bool) : Prop :=
  y.1.length + y.2.length ≤ x.1.length + x.2.length

theorem borrowInvariant_size : Dominated
    (fun z : {p : (List Bool × List Bool) × (List Bool × List Bool) //
      borrowInvariant p.1 p.2} => ⌜z.1.2⌝ₜ.size) (fun z => ⌜z.1.1⌝ₜ.size) := by
  dominated [borrowInvariant, size_encode_list_bool_le]

/-- The loop consumes callback growth specifications; no overall credit constant is supplied. -/
theorem hasProgramIn_borrow :
    HasProgramIn borrow hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBorrow
  fill_hole program in
    source_fun_prop using loop (test := borrowContinues) (next := borrowStep)
      (finish := borrowFinish) (invariant := borrowInvariant) (measure := fun x => x.1.length)
      (step := fun _ => 1) (stop := fun x => ⌜x⌝ₜ.size) (space := fun x => ⌜x⌝ₜ.size)
  case equation =>
    rintro ⟨xs, acc⟩
    cases xs with
    | nil => simp [borrow, borrowContinues, borrowFinish, BitList.decrement]
    | cons b bs => cases b <;> simp [borrow, borrowContinues, borrowStep, borrowFinish,
        BitList.decrement, List.reverse_cons, List.append_assoc]
  case initial => exact fun _ => le_rfl
  case next_state =>
    rintro ⟨xs, acc⟩ ⟨ys, buf⟩ hi ht
    cases ys <;> simp_all [borrowContinues, borrowStep, borrowInvariant]
    omega
  case decreases =>
    rintro x ⟨ys, buf⟩ _ ht
    cases ys <;> simp_all [borrowContinues, borrowStep]
  case input_size => exact borrowInvariant_size
  case check_peak => exact borrowInvariant_size
  case step_peak => exact borrowInvariant_size
  case stop_peak => exact borrowInvariant_size
  case stop_time => exact borrowInvariant_size
  case step_pos => exact fun _ => Nat.zero_lt_one
  case stop_pos => exact fun _ => Tree.size_pos _

theorem _root_.Complexity.BitList.hasProgramIn_decrement :
    HasProgramIn BitList.decrement hole(⊢ program) IsO(fun xs => ⌜xs⌝ₜ.size)
      IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programDecrement
  have h (xs : List Bool) : BitList.decrement xs = borrow (xs, []) := by simp [borrow]
  fill_hole program in source_fun_prop [h, hasProgramIn_borrow]

theorem _root_.Nat.hasProgramIn_pred :
    HasProgramIn Nat.pred hole(⊢ program) IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programPred
  refine HasProgramInO.toHasProgramIn ?_
  fill_hole program in
    exact (HasProgramInO.of_encode (by intro n; simp [Nat.pred_eq_sub_one, encode_nat_tree])
      (Nat.hasProgramIn_bits.toHasProgramInO.comp
        BitList.hasProgramIn_decrement.toHasProgramInO)).mono
      (Dominated.of_le fun n => by simp [size_encode_bits])
      (Dominated.of_le fun n => by simp [size_encode_bits])

attribute [program] Nat.hasProgramIn_bits BitList.hasProgramIn_decrement
  Nat.hasProgramIn_pred

/-- Whether both remaining summands still have a bit. -/
def addContinues (x : Bool × List Bool × List Bool × List Bool) : Bool :=
  !x.2.1.isEmpty && !x.2.2.1.isEmpty

/-- Add the lowest bits of both summands and the carry, pushing the sum bit onto the reversed
accumulator. -/
def addStep (x : Bool × List Bool × List Bool × List Bool) :=
  match x with
  | (c, a :: xs, b :: ys, acc) =>
      ((a && b) || (c && (a || b)), xs, ys, (xor (xor a b) c) :: acc)
  | _ => x

/-- Add the carry bit to a bit string. -/
def carryFinish (x : Bool × List Bool) :=
  if x.1 then BitList.increment x.2 else x.2

theorem hasProgramIn_carryFinish :
    HasProgramIn carryFinish hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programCarryFinish
  fill_hole program in source_fun_prop [carryFinish]


attribute [local program] hasProgramIn_carryFinish


/-- End the addition loop: the accumulated bits followed by the remaining summand with the carry
added. -/
def addFinish (x : Bool × List Bool × List Bool × List Bool) :=
  let rest := if x.2.1.isEmpty then x.2.2.1 else x.2.1
  x.2.2.2.reverse ++ carryFinish (x.1, rest)

/-- The addition loop as a source function: the reversed accumulator followed by the sum of the
remaining summands with the carry. -/
def addResult (x : Bool × List Bool × List Bool × List Bool) :=
  x.2.2.2.reverse ++ BitList.addCarry x.1 x.2.1 x.2.2.1

theorem hasProgramIn_addContinues :
    HasProgramIn addContinues hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddContinues
  have hb (f : Bool × List Bool × List Bool × List Bool → Bool) :
      Dominated (fun x => ⌜f x⌝ₜ.size) (fun x => ⌜x⌝ₜ.size) :=
    (Dominated.const_of_pos 3 fun _ => Tree.size_pos _).mono_left fun x => size_encode_bool_le _
  fill_hole program in source_fun_prop [addContinues]


attribute [local program] hasProgramIn_addContinues


theorem hasProgramIn_addStep :
    HasProgramIn addStep hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddStep
  fill_hole program in source_fun_prop [addStep]


attribute [local program] hasProgramIn_addStep


theorem hasProgramIn_addFinish :
    HasProgramIn addFinish hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddFinish
  have hcarryInput : Dominated
      (fun x : Bool × List Bool × List Bool × List Bool =>
        ⌜(x.1, if x.2.1.isEmpty then x.2.2.1 else x.2.1)⌝ₜ.size)
      (fun x => ⌜x⌝ₜ.size) := by
    apply Dominated.of_le
    rintro ⟨c, xs, ys, acc⟩
    simp only [size_encode_prod]
    split <;> omega
  have hcarry := (hasProgramIn_carryFinish.toHasProgramInO.size_encode.comp
    (fun x : Bool × List Bool × List Bool × List Bool =>
      (x.1, if x.2.1.isEmpty then x.2.2.1 else x.2.1))).trans
      (hcarryInput.max_same hcarryInput)
  fill_hole program in source_fun_prop [addFinish]


attribute [local program] hasProgramIn_addFinish


/-- The number of bits held by an addition or subtraction state, which the loops do not
increase. -/
def addCount (x : Bool × List Bool × List Bool × List Bool) : ℕ :=
  x.2.1.length + x.2.2.1.length + x.2.2.2.length

theorem addCount_size_growth : Dominated
    (fun z : {p : (Bool × List Bool × List Bool × List Bool) ×
      (Bool × List Bool × List Bool × List Bool) // addCount p.2 ≤ addCount p.1} => ⌜z.1.2⌝ₜ.size)
    (fun z => ⌜z.1.1⌝ₜ.size) := by
  dominated [addCount, size_encode_list_bool_le]

theorem hasProgramIn_addResult :
    HasProgramIn addResult hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAddResult
  fill_hole program in
    source_fun_prop using loop (test := addContinues) (next := addStep) (finish := addFinish)
      (invariant := fun x y => addCount y ≤ addCount x) (measure := fun x => x.2.1.length)
      (step := fun _ => 1) (stop := fun x => ⌜x⌝ₜ.size) (space := fun x => ⌜x⌝ₜ.size)
  case equation =>
    rintro ⟨c, xs, ys, acc⟩
    cases xs <;> cases ys <;> simp [addResult, addContinues, addStep, addFinish,
      carryFinish, BitList.addCarry, List.reverse_cons, List.append_assoc]
  case initial => exact fun _ => le_rfl
  case next_state =>
    rintro x ⟨c, xs, ys, acc⟩ hi ht
    cases xs <;> cases ys <;> simp_all [addContinues, addStep, addCount]
    omega
  case decreases =>
    rintro x ⟨c, xs, ys, acc⟩ _ ht
    cases xs <;> cases ys <;> simp_all [addContinues, addStep]
  case input_size => exact addCount_size_growth
  case check_peak => exact addCount_size_growth
  case step_peak => exact addCount_size_growth
  case stop_peak => exact addCount_size_growth
  case stop_time => exact addCount_size_growth
  case step_pos => exact fun _ => Nat.zero_lt_one
  case stop_pos => exact fun _ => Tree.size_pos _

theorem hasProgramIn_add :
    HasProgramIn (fun x : ℕ × ℕ => x.1 + x.2) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programAdd
  refine HasProgramInO.toHasProgramIn ?_
  fill_hole program in
    exact HasProgramInO.of_encode (g := fun x : ℕ × ℕ => addResult (false, x.1.bits, x.2.bits, []))
      (by rintro ⟨m, n⟩; simp [addResult, BitList.addCarry_bits, encode_nat_tree])
      (by source_fun_prop [hasProgramIn_addResult])

/-- Whether a digit remains to be subtracted, or the accumulated digits start with a high
`false`. -/
def subContinues (x : Bool × List Bool × List Bool × List Bool) : Bool :=
  match x with
  | (_, [], [], false :: _) => true
  | (_, [], [], _) => false
  | _ => true

/-- Subtract the lowest digits and the borrow, a missing digit counting as `false`, pushing the
difference digit onto the reversed accumulator; once both bit strings are consumed, drop the highest
accumulated digit, which the loop does while it is `false`. -/
def subStep (x : Bool × List Bool × List Bool × List Bool) :=
  match x with
  | (c, a :: xs, b :: ys, acc) => ((if a then b && c else b || c), xs, ys, xor (xor a b) c :: acc)
  | (c, a :: xs, [], acc) => (!a && c, xs, [], xor a c :: acc)
  | (c, [], b :: ys, acc) => (b || c, [], ys, xor b c :: acc)
  | (c, [], [], _ :: acc) => (c, [], [], acc)
  | _ => x

/-- End the subtraction loop: nothing when the highest digit borrowed, and otherwise the
accumulated digits. -/
def subFinish (x : Bool × List Bool × List Bool × List Bool) :=
  if x.1 then [] else x.2.2.2.reverse

/-- The subtraction loop as a source function: `[]` when the remaining first bit string is less
than the second plus the borrow, and otherwise the binary digits of the difference with the
accumulated digits, the highest first, as its low digits. -/
def subResult (x : Bool × List Bool × List Bool × List Bool) : List Bool :=
  if BitList.toNat x.2.1 < BitList.toNat x.2.2.1 + x.1.toNat then []
  else (x.2.2.2.foldl (fun n d => Nat.bit d n)
    (BitList.toNat x.2.1 - BitList.toNat x.2.2.1 - x.1.toNat)).bits

theorem hasProgramIn_subContinues :
    HasProgramIn subContinues hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSubContinues
  fill_hole program in source_fun_prop [subContinues]

theorem hasProgramIn_subStep :
    HasProgramIn subStep hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSubStep
  fill_hole program in source_fun_prop [subStep]

theorem hasProgramIn_subFinish :
    HasProgramIn subFinish hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSubFinish
  fill_hole program in source_fun_prop [subFinish]


attribute [local program] hasProgramIn_subContinues hasProgramIn_subStep hasProgramIn_subFinish


theorem hasProgramIn_subResult :
    HasProgramIn subResult hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSubResult
  fill_hole program in
    source_fun_prop using loop (test := subContinues) (next := subStep) (finish := subFinish)
      (invariant := fun x y => addCount y ≤ addCount x)
      (measure := fun x => addCount x + x.2.1.length + x.2.2.1.length)
      (step := fun _ => 1) (stop := fun x => ⌜x⌝ₜ.size) (space := fun x => ⌜x⌝ₜ.size)
  case equation =>
    rintro ⟨c, xs, ys, acc⟩
    rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩
    · rcases acc with _ | ⟨_ | _, acc⟩ <;> cases c <;>
        simp [subResult, subContinues, subStep, subFinish, Nat.bits_foldl_bit]
    -- A round keeps whether the difference is negative, and the difference where it is not.
    all_goals
      simp only [subResult, subContinues, subStep, ite_true, BitList.toNat_cons, BitList.toNat_nil,
        List.foldl_cons]
      refine ite_congr (propext ?_) (fun _ => rfl) fun h => congrArg
        (fun n => (List.foldl (fun n d => Nat.bit d n) n acc).bits) ?_
      all_goals rcases c <;> (try rcases a) <;> (try rcases b) <;> simp [Nat.bit_val] at * <;> omega
  case initial => exact fun _ => le_rfl
  case next_state =>
    rintro x ⟨c, xs, ys, acc⟩ hi ht
    rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩ <;> rcases acc with _ | ⟨d, acc⟩ <;>
      simp_all [subContinues, subStep, addCount] <;> omega
  case decreases =>
    rintro x ⟨c, xs, ys, acc⟩ _ ht
    rcases xs with _ | ⟨a, xs⟩ <;> rcases ys with _ | ⟨b, ys⟩ <;> rcases acc with _ | ⟨d, acc⟩ <;>
      simp_all [subContinues, subStep, addCount] <;> omega
  case input_size => exact addCount_size_growth
  case check_peak => exact addCount_size_growth
  case step_peak => exact addCount_size_growth
  case stop_peak => exact addCount_size_growth
  case stop_time => exact addCount_size_growth
  case step_pos => exact fun _ => Nat.zero_lt_one
  case stop_pos => exact fun _ => Tree.size_pos _
  case time => dominated [addCount]

theorem hasProgramIn_sub :
    HasProgramIn (fun x : ℕ × ℕ => x.1 - x.2) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programSub
  refine HasProgramInO.toHasProgramIn ?_
  fill_hole program in
    exact HasProgramInO.of_encode (g := fun x : ℕ × ℕ => subResult (false, x.1.bits, x.2.bits, []))
      (by
        rintro ⟨m, n⟩
        by_cases h : m < n
        · simp [subResult, encode_nat_tree, h, Nat.sub_eq_zero_of_le h.le]
        · simp [subResult, encode_nat_tree, h])
      (by source_fun_prop [hasProgramIn_subResult])

/-- Whether one of the compared bit strings still has a bit. -/
def leContinues (x : Bool × List Bool × List Bool) :=
  !(x.2.1.isEmpty && x.2.2.isEmpty)

/-- Consume the lowest remaining bits, updating the comparison of the consumed low digits as
`BitList.leAux` does. -/
def leStep (x : Bool × List Bool × List Bool) :=
  match x with
  | (c, [], b :: ys) => (b || c, [], ys)
  | (c, a :: xs, []) => (!a && c, xs, [])
  | (c, a :: xs, b :: ys) => ((if a == b then c else b), xs, ys)
  | _ => x

/-- The comparison loop as a source function: `BitList.leAux` on the state. -/
def leResult (x : Bool × List Bool × List Bool) := BitList.leAux x.1 x.2.1 x.2.2

theorem hasProgramIn_leContinues :
    HasProgramIn leContinues hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLeContinues
  have hb (f : Bool × List Bool × List Bool → Bool) :
      Dominated (fun x => ⌜f x⌝ₜ.size) (fun x => ⌜x⌝ₜ.size) :=
    (Dominated.const_of_pos 3 fun _ => Tree.size_pos _).mono_left fun x => size_encode_bool_le _
  fill_hole program in source_fun_prop [leContinues]


attribute [local program] hasProgramIn_leContinues


theorem hasProgramIn_leStep :
    HasProgramIn leStep hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLeStep
  fill_hole program in source_fun_prop [leStep]


attribute [local program] hasProgramIn_leStep


/-- The number of bits left in a comparison state, which the loop decreases. -/
def compareCount (x : Bool × List Bool × List Bool) : ℕ :=
  x.2.1.length + x.2.2.length

theorem compareCount_size_growth : Dominated
    (fun z : {p : (Bool × List Bool × List Bool) × (Bool × List Bool × List Bool) //
      compareCount p.2 ≤ compareCount p.1} => ⌜z.1.2⌝ₜ.size) (fun z => ⌜z.1.1⌝ₜ.size) := by
  dominated [compareCount, size_encode_list_bool_le]

theorem hasProgramIn_leResult :
    HasProgramIn leResult hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLeResult
  fill_hole program in
    source_fun_prop using loop (test := leContinues) (next := leStep) (finish := Prod.fst)
      (invariant := fun x y => compareCount y ≤ compareCount x) (measure := compareCount)
      (step := fun _ => 1) (stop := fun _ => 1) (space := fun x => ⌜x⌝ₜ.size)
  case equation =>
    rintro ⟨c, xs, ys⟩
    cases xs <;> cases ys <;> simp [leContinues, leStep, leResult, BitList.leAux]
  case initial => exact fun _ => le_rfl
  case next_state =>
    rintro x ⟨c, xs, ys⟩ hi ht
    cases xs <;> cases ys <;> simp_all [leContinues, leStep, compareCount]
    all_goals omega
  case decreases =>
    rintro x ⟨c, xs, ys⟩ _ ht
    cases xs <;> cases ys <;> simp_all [leContinues, leStep, compareCount]
    all_goals omega
  case input_size => exact compareCount_size_growth
  case check_peak => exact compareCount_size_growth
  case step_peak => exact compareCount_size_growth
  case stop_peak => exact compareCount_size_growth
  case step_pos => exact fun _ => Nat.zero_lt_one
  case stop_pos => exact fun _ => Nat.zero_lt_one
  case time => dominated [compareCount]

theorem hasProgramIn_le :
    HasProgramIn (fun x : ℕ × ℕ => decide (x.1 ≤ x.2)) hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLe
  refine HasProgramInO.toHasProgramIn ?_
  fill_hole program in
    refine HasProgramInO.of_encode (g := fun x : ℕ × ℕ => leResult (true, x.1.bits, x.2.bits)) ?_
      (by source_fun_prop [hasProgramIn_leResult])
  rintro ⟨m, n⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [leResult, BitList.leAux_eq]

theorem hasProgramIn_lt :
    HasProgramIn (fun x : ℕ × ℕ => decide (x.1 < x.2)) hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programLt
  refine HasProgramInO.toHasProgramIn ?_
  fill_hole program in
    refine HasProgramInO.of_encode (g := fun x : ℕ × ℕ => leResult (false, x.1.bits, x.2.bits)) ?_
      (by source_fun_prop [hasProgramIn_leResult])
  rintro ⟨m, n⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [leResult, BitList.leAux_eq]

attribute [program] hasProgramIn_add hasProgramIn_sub hasProgramIn_le hasProgramIn_lt

/-- Addition of one by the program of the addition; its growth is stated once here. -/
theorem hasProgramIn_addOne :
    HasProgramIn (fun n : ℕ => n + 1) hole(⊢ program) IsO(fun n => ⌜n⌝ₜ.size)
      IsO(fun n => ⌜n⌝ₜ.size) := by
  abstract_hole program using programAddOne
  fill_hole program in source_fun_prop

theorem _root_.Nat.hasProgramIn_succ :
    HasProgramIn Nat.succ programAddOne IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size) :=
  hasProgramIn_addOne

attribute [program] hasProgramIn_addOne Nat.hasProgramIn_succ

theorem hasProgramIn_beq :
    HasProgramIn (fun x : ℕ × ℕ => x.1 == x.2) hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBeq
  have h : ∀ x : ℕ × ℕ, (x.1 == x.2) = (decide (x.1 ≤ x.2) && decide (x.2 ≤ x.1)) := by
    rintro ⟨m, n⟩
    apply Bool.eq_iff_iff.mpr
    simp [Nat.le_antisymm_iff]
  fill_hole program in source_fun_prop [h]

/-- Equality of natural numbers is decided by the program of `==`. -/
theorem hasProgramIn_eq :
    HasProgramIn (fun x : ℕ × ℕ => decide (x.1 = x.2)) programBeq IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) :=
  hasProgramIn_beq

attribute [program] hasProgramIn_beq hasProgramIn_eq

theorem hasProgramIn_max :
    HasProgramIn (fun x : ℕ × ℕ => max x.1 x.2) hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMax
  fill_hole program in source_fun_prop [Nat.max_def]

theorem hasProgramIn_min :
    HasProgramIn (fun x : ℕ × ℕ => min x.1 x.2) hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMin
  fill_hole program in source_fun_prop [Nat.min_def]

attribute [program] hasProgramIn_max hasProgramIn_min

/-- Whether the multiplier still has a bit. -/
def mulContinues (x : ℕ × ℕ × List Bool) : Bool := !x.2.2.isEmpty

/-- Add the multiplicand to the accumulator when the lowest remaining bit of the multiplier is set,
and double the multiplicand. -/
def mulStep (x : ℕ × ℕ × List Bool) :=
  match x with
  | (acc, a, b :: bs) => (if b then acc + a else acc, a + a, bs)
  | _ => x

/-- The multiplication loop as a source function: the accumulator plus the multiplicand times the
remaining bits of the multiplier. -/
def mulResult (x : ℕ × ℕ × List Bool) : ℕ := x.1 + x.2.1 * BitList.toNat x.2.2

theorem hasProgramIn_mulContinues :
    HasProgramIn mulContinues hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMulContinues
  fill_hole program in source_fun_prop [mulContinues]

theorem hasProgramIn_mulStep :
    HasProgramIn mulStep hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMulStep
  -- The code of a computed sum is not yet known to `dominated` (plan W84); for now it is given
  -- here.
  have hsum (m n : ℕ) : ⌜m + n⌝ₜ.size ≤ 4 * (⌜m⌝ₜ.size + ⌜n⌝ₜ.size) + 5 := by
    have := Nat.length_bits_add_le m n
    have := size_encode_nat_le_length_bits (m + n)
    have := length_bits_le_size_encode m
    have := length_bits_le_size_encode n
    omega
  fill_hole program in source_fun_prop (disch := dominated [hsum]) [mulStep]


attribute [local program] hasProgramIn_mulContinues hasProgramIn_mulStep


/-- The number of binary digits bounding a multiplication state, which the loop does not
increase. -/
def mulCount (x : ℕ × ℕ × List Bool) : ℕ :=
  max x.1.bits.length x.2.1.bits.length + x.2.2.length

theorem mulCount_size_growth : Dominated
    (fun z : {p : (ℕ × ℕ × List Bool) × (ℕ × ℕ × List Bool) // mulCount p.2 ≤ mulCount p.1} =>
      ⌜z.1.2⌝ₜ.size) (fun z => ⌜z.1.1⌝ₜ.size) := by
  dominated [mulCount, size_encode_nat_le_length_bits, length_bits_le_size_encode,
    size_encode_list_bool_le]

theorem hasProgramIn_mulResult :
    HasProgramIn mulResult hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size ^ 2)
      IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMulResult
  fill_hole program in
    source_fun_prop using loop (test := mulContinues) (next := mulStep) (finish := Prod.fst)
      (invariant := fun x y => mulCount y ≤ mulCount x) (measure := fun x => x.2.2.length)
      (step := fun x => ⌜x⌝ₜ.size) (stop := fun _ => 1) (space := fun x => ⌜x⌝ₜ.size)
  case equation =>
    rintro ⟨acc, a, bs⟩
    cases bs with
    | nil => simp [mulResult, mulContinues]
    | cons b bs => cases b <;> simp [mulResult, mulContinues, mulStep] <;> ring
  case initial => exact fun _ => le_rfl
  case next_state =>
    rintro x ⟨acc, a, _ | ⟨b, bs⟩⟩ hi ht
    · simp [mulContinues] at ht
    · have := Nat.length_bits_add_le acc a
      have := Nat.length_bits_add_le a a
      cases b <;> simp_all [mulStep, mulCount] <;> omega
  case decreases =>
    rintro x ⟨acc, a, _ | ⟨b, bs⟩⟩ _ ht <;> simp_all [mulContinues, mulStep]
  case input_size => exact mulCount_size_growth
  case check_peak => exact mulCount_size_growth
  case step_peak => exact mulCount_size_growth
  case stop_peak => exact mulCount_size_growth
  case step_time => exact mulCount_size_growth
  case step_pos => exact fun _ => Tree.size_pos _
  case stop_pos => exact fun _ => Nat.zero_lt_one

theorem hasProgramIn_mul :
    HasProgramIn (fun x : ℕ × ℕ => x.1 * x.2) hole(⊢ program)
      IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programMul
  have h (x : ℕ × ℕ) : x.1 * x.2 = mulResult (0, x.1, x.2.bits) := by simp [mulResult]
  fill_hole program in source_fun_prop [h, hasProgramIn_mulResult]

attribute [program] hasProgramIn_mul

end Complexity.TreeProgram.Source
