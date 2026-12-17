/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Library

/-! # Growths made of steps, construct by construct

For each construct whose growth is made of the growths of its steps, the simplest use, stated with
`IsPoly` in the code size and, where there is a natural exact bound, with that bound. A use closed
by `fill_hole program in source_fun_prop` alone guards that the translation settles its growth;
a use that is not records the limit and its plan item. Folds, maps and checks of the elements are
covered in `Traversal` (`FoldGrowth`, `MapGrowth`, `AllAnyGrowth`), iterations in `Iteration`
(`IterateGrowth`). Tail loops and stack recursion are not here: they take an invariant or a scale
from the user with `using loop` and `using recursion` (tests `TailRecursion`,
`AsymptoticTailRecursion`, `Recursion`), and the growth of a stack recursion has no rule that
settles it (plan W83). -/

open Complexity TreeProgram Complexity.TreeProgram.Source

namespace ComplexityTest.SourceTranslation.GrowthCoverage

section Fold

-- A fold whose callback captures nothing and keeps a state of bounded size: polynomial, and
-- linear in time and peak. The captured forms are in `Traversal` (`FoldGrowth`), with the limit
-- on explicit time bounds of higher degree.
example : HasProgramIn (fun xs : List ℕ => xs.foldl (fun b u => b || u == 0) false)
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun xs : List ℕ => xs.foldl (fun b u => b || u == 0) false)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

end Fold

section Check

-- A check of every element of a list with a predicate capturing nothing: polynomial, and linear
-- in time and peak. The captured forms and membership are in `Traversal` (`AllAnyGrowth`).
example : HasProgramIn (fun xs : List ℕ => xs.all (fun u => u == 0))
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun xs : List ℕ => xs.all (fun u => u == 0))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

end Check

section Branch

-- A condition on the input: the growth is an `if` on it, split by cases. Guards the cases of
-- `dominated` on a polynomial statement, with a traversal in a branch.
example : HasProgramIn
    (fun x : Bool × List (List ℕ) => if x.1 then x.2.map List.reverse else x.2)
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Linear branches give a linear growth, compared pointwise.
example : HasProgramIn (fun x : Bool × List ℕ => if x.1 then x.2.reverse else x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Records a limit: against a linear bound, `dominated` splits an `if` by cases only against a power
-- of degree at least 2, so a traversal in a branch, linear itself, is left to the user (plan W76,
-- item 2). The user splits the condition by `Dominated.ite`; this proof should go when `if` is
-- split for both kinds of goal.
example : HasProgramIn
    (fun x : Bool × List (List ℕ) => if x.1 then x.2.map List.reverse else x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop
  all_goals dominated
  all_goals
    refine (Dominated.ite (g := fun x => ⌜x⌝ₜ.size) (g' := fun x => ⌜x⌝ₜ.size) ?_ ?_
      (fun x : Bool × List (List ℕ) => x.1 = true)).mono fun x => by split <;> rfl
  all_goals dominated

def headReverse : List (List ℕ) → List ℕ
  | [] => []
  | xs :: _ => xs.reverse

-- A `match` whose branches have linear growths: the growth is a `match` on the input, compared
-- pointwise by cases.
example : HasProgramIn headReverse hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size)
    (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop [headReverse]

example : HasProgramIn headReverse hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size)
    IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop [headReverse]

def tailReverses : List (List ℕ) → List (List ℕ)
  | [] => []
  | _ :: xss => xss.map List.reverse

-- Records a limit: a `match` on a pattern is compared pointwise only, so a traversal in a branch
-- is not settled, polynomial or linear (plan W2, the branch rule for `match`).
example : True := by
  fail_if_success
    have : HasProgramIn tailReverses hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size)
        (IsPoly fun x => ⌜x⌝ₜ.size) := by
      fill_hole program in source_fun_prop [tailReverses]
  trivial

-- Records a limit: in a `match` on a computed list, the tail bound by the pattern is not related
-- to the input, so its code is not bounded (plan W87). The head of the computed list is bounded,
-- and so is the tail in a `match` on the input itself. When this starts to succeed, a function
-- may read the end of a list by a `match` on the reversed list.
example : True := by
  fail_if_success
    have : Dominated (fun x : List Bool => match x.reverse with
        | [] => 1
        | _ :: b => ⌜b⌝ₜ.size) fun x => ⌜x⌝ₜ.size := by
      dominated
  trivial

end Branch

section Vector

-- Reading a stored vector at a stored index: polynomial, in time within the square of the code
-- and in peak within the code.
example : HasProgramIn (fun x : Σ n, FinVector ℕ n × Fin n => x.2.1.get x.2.2) hole(⊢ program)
    (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun x : Σ n, FinVector ℕ n × Fin n => x.2.1.get x.2.2) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards that the code of a mapped vector is known as that of the mapped list of its entries
-- (`IsPoly.size_encode_finVector_map`): mapping a stored vector is polynomial in time and peak.
example : HasProgramIn
    (fun x : Σ n, FinVector Bool n => (⟨x.1, x.2.map (!·)⟩ : Σ n, FinVector Bool n))
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards the linear bound of the same map (`Dominated.size_encode_finVector_map`): time and peak
-- within the code.
example : HasProgramIn
    (fun x : Σ n, FinVector Bool n => (⟨x.1, x.2.map (!·)⟩ : Σ n, FinVector Bool n))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards a map whose callback grows with the entry (`IsPoly.size_encode_finVector_map`): the
-- entry's code is bounded by the vector's through `size_encode_le_finVector_of_mem`.
example : HasProgramIn (fun x : Σ n, FinVector (List ℕ) n =>
      (⟨x.1, x.2.map List.reverse⟩ : Σ n, FinVector (List ℕ) n))
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards the quadratic bound of a map whose callback captures an outer list
-- (`Dominated.size_encode_finVector_map_of_mul`): each image is the captured list plus the entry,
-- bounded through `size_encode_le_finVector_of_mem`, times the length.
example : HasProgramIn (fun x : Σ n, List ℕ × FinVector (List ℕ) n =>
      (⟨x.1, x.2.2.map (fun l => x.2.1 ++ l)⟩ : Σ n, FinVector (List ℕ) n))
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size ^ 2) := by
  fill_hole program in source_fun_prop

-- Guards the polynomial bounds for a vector built pointwise by mapping over `FinVector.finRange`.
example : HasProgramIn (fun x : Σ n, FinVector Bool n =>
      (⟨x.1, (FinVector.finRange x.1).map (fun i => !x.2.get i)⟩ : Σ n, FinVector Bool n))
    hole(⊢ program) (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

end Vector

section Library

-- Library functions implemented by loops have closed growths: a lookup in a list and a range of
-- the length of a list compose without the user, within the square of the code.
example : HasProgramIn (fun x : List ℕ × ℕ => x.1[x.2]?) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun xs : List ℕ => List.range xs.length) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size ^ 2) IsO(fun x => ⌜x⌝ₜ.size ^ 2) := by
  fill_hole program in source_fun_prop

-- A sum used again: the code of the computed sum is bounded by those of its operands
-- (`size_encode_nat_add_le`, plan W84). A failure means that `dominated` no longer knows it.
example : HasProgramIn (fun x : ℕ × ℕ => x.1 + x.2 + x.1) hole(⊢ program)
    (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

example : HasProgramIn (fun x : ℕ × ℕ => x.1 + x.2 + x.1) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  fill_hole program in source_fun_prop

end Library

end ComplexityTest.SourceTranslation.GrowthCoverage
