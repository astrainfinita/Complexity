/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Classes.TreeFunctions.EncodeTree
public import Complexity.Classes.TreeFunctions.Composition

/-! # Polynomial-time fuel

`exists_fuel_mem_fp`: for a bound polynomial in the input code size, a polynomial-time function
gives a list of units at least as long. It turns a polynomial bound into fuel computed by a tree
machine, as `nstack_of_bits_verifier` takes it.

The list is the code size plus one in unary (one unit per bit of `BitList.encodeTree` of the code,
and one more), with its length squared a fixed number of times (`Fuel.square`).
-/

@[expose] public section

namespace Complexity.TreeMachine.Fuel

open TreeProgram TreeProgram.Source

/-- The code size of any uniquely encoded value plus one, in unary, is computed in polynomial
time. -/
theorem unary_mem_fp {α : Type*} [UniqueEncoding Tree α] :
    (fun a : α => () :: (BitList.encodeTree ⌜a⌝ₜ).map fun _ => ()) ∈ FP .sizeCostTree := by
  model_fun_prop

/-- A list whose length is the square of the length of `l`. -/
def square (l : List Unit) : List Unit := l.foldl (fun acc _ => acc ++ l) []

theorem length_square (l : List Unit) : (square l).length = l.length ^ 2 := by
  simp [square, sq]

theorem hasProgramIn_square : HasProgramIn square hole(⊢ program)
    (IsPoly fun l => ⌜l⌝ₜ.size) (IsPoly fun l => ⌜l⌝ₜ.size) := by
  abstract_hole program using programSquare
  -- The accumulator after each prefix of the list, which the fold rules ask for.
  have hacc : IsPoly (fun z : {z : List Unit × List Unit // z.2 <+: z.1} => ⌜z.1.1⌝ₜ.size)
      fun z => ⌜z.1.2.foldl (fun acc _ => acc ++ z.1.1) []⌝ₜ.size := by
    refine isPoly_iff_exists_le_mul_add_one_pow.2 ⟨2, 1, fun z => ?_⟩
    have h1 : (z.1.2.foldl (fun acc _ => acc ++ z.1.1) []).length =
        z.1.2.length * z.1.1.length := by simp
    have h2 := z.2.length_le
    simp only [size_encode_list_unit, h1, Nat.one_mul]
    nlinarith
  fill_hole program in source_fun_prop [square]

theorem iterate_square_mem_fp (k : ℕ) : square^[k] ∈ FP .sizeCostTree := by
  induction k with
  | zero => exact fp_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact fp_comp hasProgramIn_square.mem_fp_sizeCost ih

theorem length_iterate_square (k : ℕ) (l : List Unit) :
    (square^[k] l).length = l.length ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', length_square, ih, ← pow_mul, pow_succ]

end Complexity.TreeMachine.Fuel

namespace Complexity.TreeMachine

open Fuel

/-- A bound polynomial in the input code size is exceeded by the length of a list of units computed
in polynomial time. -/
theorem exists_fuel_mem_fp {α : Type*} [UniqueEncoding Tree α] (b : α → ℕ)
    (hb : IsPoly (fun a => ⌜a⌝ₜ.size) b) :
    ∃ fuel : α → List Unit, fuel ∈ FP .sizeCostTree ∧ ∀ a, b a ≤ (fuel a).length := by
  obtain ⟨d, C, h⟩ := isPoly_iff_exists_le_mul_add_one_pow.1 hb
  refine ⟨fun a => square^[C + d] (() :: (BitList.encodeTree ⌜a⌝ₜ).map fun _ => ()), ?_,
    fun a => ?_⟩
  · exact fp_comp (iterate_square_mem_fp _) unary_mem_fp
  · have hn : 2 ≤ ⌜a⌝ₜ.size + 1 := Nat.succ_le_succ (Tree.size_pos _)
    rw [length_iterate_square, List.length_cons, List.length_map, BitList.length_encodeTree]
    calc b a ≤ C * (⌜a⌝ₜ.size + 1) ^ d := h a
      _ ≤ (⌜a⌝ₜ.size + 1) ^ C * (⌜a⌝ₜ.size + 1) ^ d :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn C))
      _ = (⌜a⌝ₜ.size + 1) ^ (C + d) := (pow_add _ _ _).symm
      _ ≤ (⌜a⌝ₜ.size + 1) ^ 2 ^ (C + d) := Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le

end Complexity.TreeMachine
