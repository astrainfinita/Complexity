/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Tactic.TreeProgram.TailRecursion

/-! # Writing trees as bit strings by tree programs

`BitList.hasProgramIn_encodeTree`: `BitList.encodeTree`, the prefix code of a tree, takes time and
peak linear in the code of the tree. It is computed by a tail loop on a worklist of trees and the
reversed bits written so far, the dual of `BitList.hasProgramIn_toTree`.
-/

@[expose] public section

namespace Complexity.BitList

open TreeProgram TreeProgram.Source

/-- The state of the loop computing `encodeTree`, read as its result: the reversed bits written so
far, followed by the codes of the trees of the worklist. -/
private def encodeTree.go (x : List Tree × List Bool) : List Bool :=
  x.2.reverse ++ x.1.flatMap encodeTree

/-- One round of the loop computing `encodeTree`: write the bit of the first tree of the worklist,
replacing a node by its two subtrees. -/
private def encodeTree.step (x : List Tree × List Bool) : List Tree × List Bool :=
  match x.1 with
  | .nil :: rest => (rest, false :: x.2)
  | .pair a b :: rest => (a :: b :: rest, true :: x.2)
  | [] => x

/-- Writing the prefix code of a tree takes time and peak linear in the code of the tree. -/
@[program] theorem hasProgramIn_encodeTree : HasProgramIn encodeTree hole(⊢ program)
    IsO(fun t => ⌜t⌝ₜ.size) IsO(fun t => ⌜t⌝ₜ.size) := by
  abstract_hole program using programEncodeTree
  -- A round, with its bounds given in the form the loop obligations expect.
  have hstep : HasProgramIn encodeTree.step hole(⊢ step) IsO(fun _ => 1)
      IsO(fun x => ⌜x⌝ₜ.size) := by
    fill_hole step in source_fun_prop [encodeTree.step]
  -- The code of the worklist, and its length bounded by its total size.
  have hcode (ws : List Tree) : ⌜ws⌝ₜ.size = (ws.map Tree.size).sum + ws.length + 1 :=
    size_encode_list ws
  have hlen (ws : List Tree) : ws.length ≤ (ws.map Tree.size).sum := by
    simpa only [List.length_map] using List.length_le_sum_of_one_le (ws.map Tree.size)
      (List.forall_mem_map.2 fun t _ => Tree.size_pos t)
  -- Under the invariant, a reached state is within a multiple of the code of the initial one.
  have hsize : Dominated (fun z : {p : (List Tree × List Bool) × (List Tree × List Bool) //
      (p.2.1.map Tree.size).sum + p.2.2.length ≤ (p.1.1.map Tree.size).sum + p.1.2.length} =>
      ⌜z.1.2⌝ₜ.size) fun z => ⌜z.1.1⌝ₜ.size := by
    dominated [hcode, hlen, size_encode_list_bool_le]
  -- Every round moves one node from the worklist to the written bits.
  have hgo : HasProgramIn encodeTree.go hole(⊢ go) IsO(fun x => ⌜x⌝ₜ.size)
      IsO(fun x => ⌜x⌝ₜ.size) := by
    fill_hole go in
      source_fun_prop using loop (test := fun x => !x.1.isEmpty) (next := encodeTree.step)
        (finish := fun x => x.2.reverse)
        (invariant := fun x y => (y.1.map Tree.size).sum + y.2.length ≤
          (x.1.map Tree.size).sum + x.2.length)
        (measure := fun x => (x.1.map Tree.size).sum)
        (step := fun _ => 1) (stop := fun x => ⌜x⌝ₜ.size) (space := fun x => ⌜x⌝ₜ.size)
    case equation =>
      rintro ⟨_ | ⟨_ | ⟨⟨⟩, a, b⟩, ws⟩, acc⟩ <;> simp [encodeTree.go, encodeTree.step]
    case initial => exact fun _ => le_rfl
    case next_state | decreases =>
      rintro x ⟨_ | ⟨_ | ⟨⟨⟩, a, b⟩, ws⟩, acc⟩ h ht <;>
        simp only [encodeTree.step, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          List.map_cons, List.sum_cons, List.length_cons, Tree.size_nil, Tree.size_pair]
          at h ht ⊢ <;>
        omega
    case step_pos => exact fun _ => Nat.zero_lt_one
    case stop_pos => exact fun _ => Tree.size_pos _
  have h (t : Tree) : encodeTree t = encodeTree.go ([t], []) := by simp [encodeTree.go]
  fill_hole program in source_fun_prop [h]

end Complexity.BitList
