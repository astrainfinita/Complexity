/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Mathlib.Data.Nat.Digits.Lemmas

/-! # Little-endian binary arithmetic -/

@[expose] public section

namespace Complexity.BitList

/-- Interpret a little-endian bit string, allowing high zero padding. -/
def toNat (xs : List Bool) : ℕ := Nat.ofDigits 2 (xs.map Bool.toNat)

@[simp] theorem toNat_bits (n : ℕ) : toNat n.bits = n := by
  change Nat.ofDigits 2 (n.bits.map (fun b ↦ bif b then 1 else 0)) = n
  rw [← Nat.digits_two_eq_bits, Nat.ofDigits_digits]

@[simp] theorem toNat_nil : toNat [] = 0 := rfl

@[simp] theorem toNat_cons (a : Bool) (xs : List Bool) :
    toNat (a :: xs) = a.toNat + 2 * toNat xs := rfl

/-- Increment a bit string by carrying across its low `true` bits. -/
@[simp] def increment : List Bool → List Bool
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: increment xs

@[simp] theorem increment_bits (n : ℕ) : increment n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    cases b with
    | false =>
      have h : n ≠ 0 := by simpa using hn
      simp [Nat.bit, Nat.bit0_bits n h]
    | true =>
      rw [show Nat.bit true n + 1 = 2 * (n + 1) by simp [Nat.bit]; omega]
      simp [Nat.bit, ih]

theorem length_increment_le (xs : List Bool) : (increment xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons b xs ih => cases b <;> simp_all

/-- Subtract one from a canonical binary numeral, dropping its last bit when necessary. -/
@[simp] def decrement : List Bool → List Bool
  | [] => []
  | false :: xs => true :: decrement xs
  | true :: xs => if xs.isEmpty then [] else false :: xs

@[simp] theorem decrement_bits (n : ℕ) : decrement n.bits = (n - 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    cases b with
    | false =>
      have h : n ≠ 0 := by simpa using hn
      have he : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      simp [Nat.bit, Nat.bit0_bits n h, ih, he]
    | true =>
      by_cases h : n = 0
      · subst n; simp [Nat.bit]
      · have hb : n.bits ≠ [] := by
          intro hb
          exact h (by simpa [hb, toNat] using (toNat_bits n).symm)
        simp [Nat.bit, Nat.bit0_bits n h, hb]

theorem length_decrement_le (xs : List Bool) : (decrement xs).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih => cases b <;> simp_all; split <;> simp_all

/-- A smaller number has no more binary digits. -/
theorem _root_.Nat.length_bits_le_length_bits {m n : ℕ} (h : m ≤ n) :
    m.bits.length ≤ n.bits.length := by
  simpa only [Nat.digits_two_eq_bits, List.length_map] using Nat.le_length_digits_le 2 m n h

/-- Add two little-endian bit strings with an incoming carry. -/
def addCarry (c : Bool) : List Bool → List Bool → List Bool
  | [], ys => if c then increment ys else ys
  | xs, [] => if c then increment xs else xs
  | a :: xs, b :: ys => (xor (xor a b) c) ::
      addCarry ((a && b) || (c && (a || b))) xs ys

theorem addCarry_bits (c : Bool) (m n : ℕ) :
    addCarry c m.bits n.bits = (m + n + c.toNat).bits := by
  induction m using Nat.binaryRec' generalizing c n with
  | zero => cases c <;> simp [addCarry]
  | bit a m hm ih =>
    induction n using Nat.binaryRec' with
    | zero =>
      cases c with
      | false => simp [addCarry, Nat.bits_append_bit _ _ hm]
      | true =>
        simpa [addCarry, Nat.bits_append_bit _ _ hm] using increment_bits (Nat.bit a m)
    | bit b n hn _ =>
      rw [Nat.bits_append_bit _ _ hm, Nat.bits_append_bit _ _ hn, addCarry, ih]
      have he : Nat.bit a m + Nat.bit b n + c.toNat =
          Nat.bit (xor (xor a b) c) (m + n + ((a && b) || (c && (a || b))).toNat) := by
        cases a <;> cases b <;> cases c <;> simp [Nat.bit, Bool.toNat] <;> omega
      rw [he, Nat.bits_append_bit]
      intro h
      cases a <;> cases b <;> cases c <;> simp_all

theorem length_addCarry_le (c : Bool) (xs ys : List Bool) :
    (addCarry c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil => cases c <;> simp [addCarry, length_increment_le]
  | cons a xs ih =>
    cases ys with
    | nil =>
      have := length_increment_le (a :: xs)
      cases c <;> simp_all [addCarry]
    | cons b ys =>
      have := ih ((a && b) || (c && (a || b))) ys
      simp only [addCarry, List.length_cons]
      omega

/-- A sum has at most one binary digit more than the larger summand. -/
theorem _root_.Nat.length_bits_add_le (m n : ℕ) :
    (m + n).bits.length ≤ max m.bits.length n.bits.length + 1 := by
  simpa [addCarry_bits] using length_addCarry_le false m.bits n.bits

/-- A product has at most as many binary digits as its factors together. -/
theorem _root_.Nat.length_bits_mul_le (m n : ℕ) :
    (m * n).bits.length ≤ m.bits.length + n.bits.length := by
  have h : (Nat.digits 2 (m * n)).length ≤ (Nat.digits 2 m).length + (Nat.digits 2 n).length := by
    rw [Nat.digits_length_le_iff one_lt_two, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_base_pow_length_digits one_lt_two)
      (Nat.lt_base_pow_length_digits one_lt_two)
  simpa only [Nat.digits_two_eq_bits, List.length_map] using h

/-- Appending low digits, the highest first, below a positive number. -/
theorem _root_.Nat.bits_foldl_bit {n : ℕ} (hn : n ≠ 0) (ds : List Bool) :
    (ds.foldl (fun m d => Nat.bit d m) n).bits = ds.reverse ++ n.bits := by
  induction ds generalizing n with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih (Nat.bit_ne_zero d hn), Nat.bits_append_bit _ _ fun h => absurd h hn]
    simp

/-- Compare from low to high; `c` is the comparison of the already consumed low digits. -/
def leAux (c : Bool) : List Bool → List Bool → Bool
  | [], [] => c
  | a :: xs, [] => leAux (!a && c) xs []
  | [], b :: ys => leAux (b || c) [] ys
  | a :: xs, b :: ys => leAux (if a == b then c else b) xs ys

theorem leAux_eq (c : Bool) (xs ys : List Bool) :
    leAux c xs ys = decide (toNat xs + (!c).toNat ≤ toNat ys) := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [leAux]
    | cons b ys ih =>
      rw [leAux, ih]
      cases b <;> cases c <;> simp
      omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      rw [leAux, ih]
      cases a <;> cases c <;> simp
    | cons b ys =>
      rw [leAux, ih]
      cases a <;> cases b <;> cases c <;> simp
      all_goals omega

/-- The binary digits of natural numbers are the lists of Booleans whose last element, if any, is
`true`. -/
theorem exists_bits_eq_iff : ∀ {xs : List Bool},
    (∃ n : ℕ, n.bits = xs) ↔ xs.getLast?.getD true = true
  | [] => ⟨fun _ => rfl, fun _ => ⟨0, Nat.zero_bits⟩⟩
  | [b] => by
    refine ⟨fun ⟨n, hn⟩ => ?_, fun (h : b = true) => ⟨1, h ▸ Nat.one_bits⟩⟩
    have h := toNat_bits n
    rw [hn] at h
    cases b
    · simp only [toNat_cons, Bool.toNat_false, toNat_nil] at h
      simp [← h] at hn
    · rfl
  | b :: c :: xs => by
    rw [List.getLast?_cons_cons, ← exists_bits_eq_iff]
    refine ⟨fun ⟨n, hn⟩ => ⟨n.div2, by rw [Nat.div2_bits_eq_tail, hn, List.tail_cons]⟩,
      fun ⟨m, hm⟩ => ⟨Nat.bit b m, ?_⟩⟩
    rw [Nat.bits_append_bit m b fun h => by simp [h] at hm, hm]

end Complexity.BitList
