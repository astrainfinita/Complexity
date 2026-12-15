/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Tactic.TreeProgram.Primitives
public import Mathlib.Data.Finset.Sort

/-! # Programs of functions on finite types

A function on a finite type has a program of constant time and space (`hasProgramIn_ofFintype`).
Its program looks the input's code up in a table of the codes of the inputs and of their values
(`programOfTable`): it compares the input's code with each input code in turn, testing roots along
that code (`programSubtreeEq`), and writes the value's code of the first that matches. The table
lists the inputs in the lexicographic order of the bit strings of their codes (`listByCode`), so
the program is a computable definition built from `Finset.univ`. For a concrete type `decide_cbv`
evaluates this order; `decide` does not, since `Finset.sort` is defined by well-founded recursion.

The program is not registered with `program`; a translation uses it where
`hasProgramIn_ofFintype f` is listed.
-/

@[expose] public section

open Complexity TreeProgram

namespace Complexity.TreeProgram.Source

open Internal (HasProgramInO)

/-- Tests whether the subtree of the input's code at `p` is `t`, along the structure of `t`: for the
empty tree the root at `p` is empty; for a pair it is not, and the subtrees at `p ++ [false]` and
`p ++ [true]` are its two components. -/
def programSubtreeEq (p : List Bool) : Tree → Value → Code Value
  | Tree.nil => fun v => do
    let test ← Code.eval (v.expression.subtree p) >>= Tree.programRoot
    Bool.Code.matchOn test (Code.eval (.ofTree ⌜true⌝ₜ)) (Code.eval (.ofTree ⌜false⌝ₜ))
  | Tree.pair a b => fun v => do
    let test ← Code.eval (v.expression.subtree p) >>= Tree.programRoot
    Bool.Code.matchOn test (Code.eval (.ofTree ⌜false⌝ₜ)) do
      let test ← programSubtreeEq (p ++ [false]) a v
      Bool.Code.matchOn test (Code.eval (.ofTree ⌜false⌝ₜ)) (programSubtreeEq (p ++ [true]) b v)

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β]

/-- Comparing a subtree of the input's code with a fixed tree takes constant time. -/
theorem hasProgramIn_subtreeEq (p : List Bool) (t : Tree) :
    HasProgramIn (fun x : α => decide (⌜x⌝ₜ.subtree p = t)) (programSubtreeEq p t)
      IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  -- The root of the input's code at a path.
  have hc (q : List Bool) : HasProgramInO (fun x : α => (⌜x⌝ₜ.subtree q).root)
      (fun v => Code.eval (v.expression.subtree q) >>= Tree.programRoot)
      (fun _ => 1) (fun x => ⌜x⌝ₜ.size) :=
    ((HasProgramInO.subtree q fun _ => Tree.encode_self _).comp
      Tree.hasProgramIn_root.toHasProgramInO).mono
      (by dominated) (Dominated.of_le fun x => by simpa using Tree.size_subtree_le ⌜x⌝ₜ q)
  induction t generalizing p with
  | nil =>
    rw [programSubtreeEq]
    refine (((hc p).ite (.const false) (.const true)).congr ?_).mono ?_ ?_ |>.toHasProgramIn
    · funext x
      rcases ⌜x⌝ₜ.subtree p with _ | ⟨⟨⟩, _, _⟩ <;> simp
    · dominated
    · dominated
  | node _ a b iha ihb =>
    rw [programSubtreeEq]
    refine (((hc p).ite ((iha _).toHasProgramInO.ite (ihb _).toHasProgramInO (.const false))
      (.const false)).congr ?_).mono ?_ ?_ |>.toHasProgramIn
    · funext x
      rw [Tree.subtree_append, Tree.subtree_append]
      rcases ⌜x⌝ₜ.subtree p with _ | ⟨⟨⟩, _, _⟩ <;> simp [Tree.subtree_cons, Tree.subtree_nil]
    · dominated
    · dominated

/-- Looks the input's code up in a table of pairs of trees: compares it with each first tree in
turn, and writes the second tree of the first pair that matches, or the empty tree if none does. -/
def programOfTable : List (Tree × Tree) → Value → Code Value
  | [] => fun _ => Code.eval (.ofTree Tree.nil)
  | (s, t) :: table => fun v => do
    let test ← programSubtreeEq [] s v
    Bool.Code.matchOn test (programOfTable table v) (Code.eval (.ofTree t))

/-- Looking the input's code up in a fixed table takes constant time. -/
theorem hasProgramIn_ofTable (table : List (Tree × Tree)) :
    HasProgramIn (fun x : α => (table.lookup ⌜x⌝ₜ).getD Tree.nil) (programOfTable table)
      IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  -- A tree is written as itself.
  have hconst (t : Tree) : HasProgramInO (fun _ : α => t) (fun _ => Code.eval (.ofTree t))
      (fun _ => 1) (fun x => ⌜x⌝ₜ.size) := by
    simpa only [Tree.encode_self] using
      (HasProgramInO.const (α := α) t).mono (.refl _) (Dominated.one fun _ => Tree.size_pos _)
  induction table with
  | nil =>
    rw [programOfTable]
    exact ((hconst Tree.nil).congr (by simp)).toHasProgramIn
  | cons e table ih =>
    obtain ⟨s, t⟩ := e
    rw [programOfTable]
    refine (((hasProgramIn_subtreeEq [] s).toHasProgramInO.ite (hconst t) ih.toHasProgramInO).congr
      ?_).mono ?_ ?_ |>.toHasProgramIn
    · funext x
      rw [List.lookup_cons, Tree.subtree_nil]
      by_cases h : ⌜x⌝ₜ = s
      · simp [h]
      · simp [h, beq_false_of_ne h]
    · dominated
    · dominated

variable (α) in
/-- The elements of a finite type, in the lexicographic order of the bit strings of their codes. -/
def listByCode [Fintype α] : List α :=
  letI := LinearOrder.lift' (fun a : α => BitList.encodeTree ⌜a⌝ₜ)
    (BitList.encodeTree_injective.comp UniqueEncoding.encode_injective)
  Finset.univ.sort (· ≤ ·)

@[simp] theorem mem_listByCode [Fintype α] (a : α) : a ∈ listByCode α := by
  simp only [listByCode, Finset.mem_sort, Finset.mem_univ]

/-- The program of a function on a finite type: it compares the input's code with the codes of the
inputs in turn, in the order of their bit strings, and writes the code of the value at the one that
matches. -/
def programOfFintype [Fintype α] (f : α → β) : Value → Code Value :=
  programOfTable ((listByCode α).map fun a => (⌜a⌝ₜ, ⌜f a⌝ₜ))

/-- A function on a finite type has a program of constant time and space. -/
theorem hasProgramIn_ofFintype [Fintype α] (f : α → β) :
    HasProgramIn f (programOfFintype f) IsO(fun _ => 1) IsO(fun _ => 1) := by
  -- The first input in the table with the code of `x` is `x`.
  have h (x : α) (l : List α) (hx : x ∈ l) :
      (l.map fun a => (⌜a⌝ₜ, ⌜f a⌝ₜ)).lookup ⌜x⌝ₜ = some ⌜f x⌝ₜ := by
    induction l with
    | nil => simp at hx
    | cons a l ih =>
      rw [List.map_cons, List.lookup_cons]
      by_cases hxa : x = a
      · simp [hxa]
      · rw [beq_false_of_ne (UniqueEncoding.encode_injective.ne hxa)]
        exact ih (by simpa [hxa] using hx)
  rw [programOfFintype]
  exact ((hasProgramIn_ofTable _).toHasProgramInO.of_encode
    (fun x => by rw [Tree.encode_self, h x _ (mem_listByCode x), Option.getD_some])
    |>.mono (.refl _) (.of_finite fun _ => Nat.one_pos)).toHasProgramIn

end Complexity.TreeProgram.Source
