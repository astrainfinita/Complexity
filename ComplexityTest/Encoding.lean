/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

import Complexity.Encoding.RawWord
import Complexity.Encoding.Fin
import Complexity.Encoding.Nat
import Mathlib.Logic.Equiv.Bool
import Mathlib.Data.Fin.VecNotation

open Complexity

namespace Complexity.EncodingTest

-- The second component is irrelevant: each Boolean has infinitely many codes.
@[instance_reducible]
private def redundant : Encoding (Bool × ℕ) Bool :=
  (UniqueEncoding.refl (Bool × ℕ)).toEncoding.map Prod.fst
    fun b => ⟨(b, 0), rfl⟩

example (b : Bool) (n : ℕ) : b ∈ redundant.decode (b, n) :=
  Part.mem_some b

-- A decoder accepting redundant codes cannot be promoted to a unique encoding.
example : ¬ ∃ c : UniqueEncoding (Bool × ℕ) Bool, c.toEncoding = redundant := by
  rintro ⟨c, h⟩
  have h₀ : false ∈ c.decode (false, 0) := by rw [h]; exact Part.mem_some false
  have h₁ : false ∈ c.decode (false, 1) := by rw [h]; exact Part.mem_some false
  have := (c.mem_decode_iff.mp h₀).symm.trans (c.mem_decode_iff.mp h₁)
  cases this

-- Generic code needs only the weaker class, even when an encoder is available.
example {R α : Type*} [UniqueEncoding R α] (a : α) : ∃ r : R, a ∈ decode α r :=
  Encoding.exists_code a

section Subtype

variable (p : ℕ → Prop)

local instance : UniqueEncoding ℕ {n // p n} := (UniqueEncoding.refl ℕ).subtype p

-- No DecidablePred instance is needed for this promise on the input.
example (n : ℕ) (h : p n) : decode {n // p n} n = Part.some (⟨n, h⟩ : {n // p n}) :=
  UniqueEncoding.decode_encode (⟨n, h⟩ : {n // p n})

example (n : ℕ) (h : ¬p n) : ¬(decode {n // p n} n).Dom := by
  rw [UniqueEncoding.dom_decode_iff]
  rintro ⟨a, rfl⟩
  exact h a.property

end Subtype

section Pullback

@[instance_reducible]
noncomputable def successor : UniqueEncoding ℕ ℕ :=
  (UniqueEncoding.refl ℕ).ofInjective Nat.succ Nat.succ_injective

example (n : ℕ) : successor.encode n = n + 1 := rfl

example (n : ℕ) : n ∈ successor.decode (n + 1) := successor.mem_decode_iff.mpr rfl

example : successor.decode 0 = Part.none := by
  apply Part.eq_none_iff.mpr
  intro n hn
  exact Nat.succ_ne_zero n (successor.mem_decode_iff.mp hn)

example {R α β : Type*} (c : UniqueEncoding R α) (e : β ≃ α) :
    (c.ofEquiv e).toEncoding = (c.ofInjective e e.injective).toEncoding := by
  apply Encoding.ext
  intro r
  apply Part.ext
  intro b
  exact (c.ofEquiv e).mem_decode_iff.trans (c.ofInjective e e.injective).mem_decode_iff.symm

@[instance_reducible]
def negated : UniqueEncoding Bool Bool := (UniqueEncoding.refl Bool).ofEquiv Equiv.boolNot

example : negated.decode false = Part.some true :=
  Part.eq_some_iff.mpr (negated.mem_decode_iff.mpr rfl)

end Pullback

section Vectors

example (v : FinVector (Fin 2) 3) : encode Tree v = encode Tree v.toList := rfl

example (v : FinVector (Fin 2) 3) : decode (FinVector (Fin 2) 3) (encode Tree v) = Part.some v :=
  UniqueEncoding.decode_encode v

example : encode Tree (FinVector.ofFn ![1, 0, 1] : FinVector (Fin 2) 3) =
    encode Tree ([1, 0, 1] : List ℕ) := rfl

example : encode Tree (FinVector.ofFn Fin.elim0 : FinVector (Fin 0) 0) = Tree.nil := rfl

example : List.decodeFinVector 2 ([false] : List Bool) = none := rfl

example : List.decodeFinVector 2 ([false, true, false] : List Bool) = none := rfl

example : (List.decodeFinVector 2 [false, true]).map (fun v => v.get 1) = some true := rfl

example : decode (Fin 0) (encode Tree (0 : ℕ)) = Part.none := by
  apply Part.eq_none_iff.mpr
  intro i
  exact Fin.elim0 i

example : decode (Fin 2) (encode Tree (2 : ℕ)) = Part.none := by
  apply Part.eq_none_iff.mpr
  intro i hi
  have hcode := UniqueEncoding.mem_decode_iff.mp hi
  have heq : i.val = 2 := by
    simpa only [encode_fin, UniqueEncoding.encode_inj] using hcode
  exact (Nat.ne_of_lt i.isLt) heq

-- Guards that a list of the wrong length does not decode to a vector.
example : decode (FinVector Bool 3) (encode Tree [false, true]) = Part.none := by
  apply Part.eq_none_iff.mpr
  intro v hv
  have heq := UniqueEncoding.mem_decode_iff.mp hv
  rw [encode_finVector, UniqueEncoding.encode_inj] at heq
  simpa using congrArg List.length heq

-- Guards that a list with an entry out of range does not decode to a vector of indices.
example : decode (FinVector (Fin 2) 2) (encode Tree ([0, 2] : List ℕ)) = Part.none := by
  apply Part.eq_none_iff.mpr
  intro v hv
  have heq := UniqueEncoding.mem_decode_iff.mp hv
  rw [← encode_finVector_map_val, encode_finVector, UniqueEncoding.encode_inj] at heq
  have h2 : 2 ∈ (v.map Fin.val).toList := by simp [heq]
  obtain ⟨i, hi⟩ := (FinVector.mem_toList_iff _ _).mp h2
  exact absurd hi (Nat.ne_of_lt (v.get i).isLt)

end Vectors

-- Both instances reuse the exact encoders used by the tree-machine simulation.
example (xs : List Bool) : ⌜xs⌝ₜ = Tree.encodeBitList xs := rfl
example (a : Tree) : ⌜a⌝₂.toList = BitList.encodeTree a := rfl

example : ⌜[false, true]⌝₂.toList =
    [true, false, true, true, false, false, false] := rfl

-- A trailing false remains distinct from the empty list under the structured code.
example : ⌜([] : List Bool)⌝₂ ≠ ⌜[false]⌝₂ := by simp

-- Tree parsing rejects surplus input instead of accepting extra representations.
example : decode Tree (RawWord.ofList [false, false]) = Part.none := by
  change (Part.none : Part Tree).bind Part.some = Part.none
  simp

-- A tree in the wrong list format does not denote a bit string.
example : decode (List Bool)
    (Tree.pair (Tree.pair Tree.nil (Tree.pair Tree.nil Tree.nil)) Tree.nil) = Part.none := by
  apply Part.eq_none_iff.mpr
  rintro (_ | ⟨(_ | _), bs⟩) <;> simp [UniqueEncoding.mem_decode_iff]

-- Raw words mark the external code carrier; structured lists have a different code.
example {Γ : Type*} (xs : List Γ) : encode (RawWord Γ) (RawWord.ofList xs) =
    RawWord.ofList xs := rfl

example : ⌜([] : List Bool)⌝₂ ≠ RawWord.ofList [] := by decide

example : True := by
  fail_if_success have := (inferInstance : Encoding Tree (RawWord Bool))
  fail_if_success have := (inferInstance : Encoding (List Bool) (List Bool))
  trivial

-- Lifting works for nonunique interpretations and stays coherent for Fin and subtypes.
example {α : Type*} [e : Encoding Tree α] {a : α} {t : Tree} (h : a ∈ decode α t) :
    a ∈ decode α (RawWord.treeEncoding.encode t) :=
  (Encoding.mem_comp_encode RawWord.treeEncoding e).mpr h

example (i : Fin 3) : ⌜i⌝₂.toList = BitList.encodeTree ⌜i⌝ₜ := rfl
example (x : {n : ℕ // n > 0}) : ⌜x⌝₂.toList = BitList.encodeTree ⌜x⌝ₜ := rfl
example (v : FinVector Bool 3) : ⌜v⌝₂.toList = BitList.encodeTree ⌜v⌝ₜ := rfl
example (n : ℕ) : ⌜n⌝₂ = ⌜n.bits⌝₂ := rfl

-- Cancel decoding before simplifying the composed encoder.
example {α : Type*} [UniqueEncoding Tree α] (a : α) : (decode α ⌜a⌝₂).Dom := by simp

-- Structural simp stops at Unit and products; projections still simplify.
example (a : Bool) (as : List Bool) : ⌜a :: as⌝ₜ = ⌜(a, as)⌝ₜ := by simp
example (a : Bool) (as : List Bool) : ⌜a :: as⌝ₜ.right = ⌜as⌝ₜ := by simp

end Complexity.EncodingTest

-- Outside the namespace mathlib's deprecated `_root_.Tree` makes `Tree` ambiguous and the type
-- prints qualified; codes still print with their notation.
/-- info: fun xs => (⌜xs⌝ₜ, ⌜xs⌝₂) : List Bool → Complexity.Tree × RawWord Bool -/
#guard_msgs in
#check fun xs : List Bool => (⌜xs⌝ₜ, ⌜xs⌝₂)
