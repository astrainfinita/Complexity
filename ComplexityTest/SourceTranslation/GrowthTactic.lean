/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Library

open Complexity TreeProgram Complexity.TreeProgram.Source
open Complexity.TreeProgram.Source.Internal (HasProgramInO)

namespace ComplexityTest.SourceTranslation.GrowthTactic

-- Sums are split; constants use the positivity of the target; fields are bounded by the input.
example : Dominated (fun x : List Bool × List Bool => 1 + ⌜x.2⌝ₜ.size + (x.2.reverse.length + 1))
    (fun x => ⌜x⌝ₜ.size) := by dominated

-- A difference equal to the target is compared as stated, before its minuend.
example : Dominated (fun xs : List Bool => ⌜xs⌝ₜ.size - 1) (fun xs => ⌜xs⌝ₜ.size - 1) := by
  dominated

-- A coefficient is found without being written by the user.
example : Dominated (fun xs : List Bool => ⌜(xs, xs.reverse, xs)⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated

def chunkWork (x : Bool × List (List Bool) × List Bool) : ℕ :=
  match x.2.1 with | [] => 1 | xs :: _ => ⌜xs⌝ₜ.size + 1

def advance (x : Bool × List (List Bool) × List Bool) :=
  match x.2.1 with
  | [] => x
  | xs :: rest => (x.1, rest, x.1 :: x.1 :: (xs.reverse ++ x.2.2))

-- Generated growth follows the source cases; the target is unfolded on request.
example : HasProgramInO advance hole(⊢ program) chunkWork (fun x => ⌜x⌝ₜ.size + 10) := by
  fill_hole program in source_fun_prop (disch := dominated [chunkWork]) [advance]

-- A statement in the list is instantiated at the matching terms of the pointwise comparison.
example (f : List Bool → List Bool) (hf : ∀ xs, ⌜f xs⌝ₜ.size ≤ 3 * ⌜xs⌝ₜ.size) :
    Dominated (fun xs : List Bool => ⌜f xs⌝ₜ.size + 1) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated [hf]

-- An equation in the list rewrites the pointwise goals.
example (f : List Bool → List Bool) (hf : ∀ xs, ⌜f xs⌝ₜ.size = ⌜xs⌝ₜ.size + 1) :
    Dominated (fun xs : List Bool => ⌜f xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated [hf]

-- A strict inequality in the list is used like the others.
example (f : List Bool → List Bool) (hf : ∀ xs, ⌜f xs⌝ₜ.size < ⌜xs⌝ₜ.size + 5) :
    Dominated (fun xs : List Bool => ⌜f xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated [hf]

-- A statement whose left side is an added literal is instantiated at the term it adds to.
example (f : List Bool → List Bool) (hf : ∀ xs, ⌜f xs⌝ₜ.size + 1 = ⌜xs⌝ₜ.size) :
    Dominated (fun xs : List Bool => ⌜f xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated [hf]

-- A statement whose left side is a variable is instantiated at its right side.
example (g : ℕ → List Bool) (hg : ∀ n, n ≤ ⌜g n⌝ₜ.size) :
    Dominated (fun n : ℕ => n) (fun n => ⌜g n⌝ₜ.size) := by
  dominated [hg]

-- A statement whose left side adds a variable is instantiated at the whole sum.
example (f g : ℕ → ℕ) (hf : ∀ x k, f x + k ≤ g x + k) :
    Dominated (fun x => 2 * (f x + 3)) (fun x => g x + 3) := by
  dominated [hf]

-- A `match` under a binder is left to the traversal rules, not split pointwise.
example : Dominated (fun x : Bool × List (Option Bool) => ⌜x.1⌝ₜ.size)
    (fun x => ⌜x⌝ₜ.size + (x.2.map (fun y => match y with | some _ => 1 | none => 0)).sum) := by
  dominated

def twice (xs : List Bool) : List Bool := xs ++ xs

theorem size_encode_twice_le (xs : List Bool) : ⌜twice xs⌝ₜ.size ≤ 2 * ⌜xs⌝ₜ.size := by
  have := size_encode_list_append xs xs
  simp only [twice]
  omega

-- Without the statement, the size of `twice xs` is unknown.
example : Dominated (fun xs : List Bool => ⌜twice xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated
  exact .of_le_mul 2 size_encode_twice_le

attribute [local dominated] size_encode_twice_le in
-- A statement registered with `@[dominated]` is used without being named.
example : Dominated (fun xs : List Bool => ⌜twice xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
  dominated

-- A list entry that is neither a definition nor a statement `a ≤ b`, `a < b` or `a = b` is an
-- error.
example : True := by
  fail_if_success
    have : Dominated (fun xs : List Bool => ⌜xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
      dominated [True.intro]
  trivial

-- A genuine fact about the source function is supplied as a hypothesis and composed.
example (f : List Bool → List Bool)
    (hf : Dominated (fun xs => ⌜f xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size)) :
    Dominated (fun x : Bool × List Bool => ⌜f x.2⌝ₜ.size + 1) (fun x => ⌜x⌝ₜ.size) := by
  have h : Dominated (fun x : Bool × List Bool => ⌜f x.2⌝ₜ.size) (fun x => ⌜x.2⌝ₜ.size) :=
    hf.comp Prod.snd
  dominated

-- A hypothesis about the outer input is used for the elements of a traversal.
example (f : List Bool → ℕ) (hf : Dominated f (fun xs => ⌜xs⌝ₜ.size)) :
    Dominated (fun xs : List Bool =>
      (List.finRange xs.length).foldr (fun i s => max (f xs + ⌜i.val⌝ₜ.size) s) 0)
      (fun xs => ⌜xs⌝ₜ.size) := by
  dominated

-- Guards chaining facts: the right side of a fact is compared with the target in turn, here
-- through a second fact.
example (a b c : ℕ → ℕ) (h1 : Dominated a b) (h2 : Dominated b c) : Dominated a c := by
  dominated

-- Records that facts chain in the same way on an `IsPoly` goal.
example (a b c : ℕ → ℕ) (h1 : Dominated a b) (h2 : Dominated b c) : IsPoly c a := by
  dominated

-- Guards facts that bound each other, on both kinds of goal: a comparison asked for again within
-- its own proof fails there, so the search ends and the summand is left open. Followed without
-- this, the two facts lead back to the same comparison forever. Against a power on the right side,
-- degree synthesis follows the facts for upper bounds, and a term asked for again within its own
-- upper bound has no degree there.
example (a b : ℕ → ℕ) (_h1 : Dominated a b) (_h2 : Dominated b a) : True := by
  fail_if_success
    have : IsPoly (fun n => n) a := by
      dominated
      done
  fail_if_success
    have : Dominated a (fun _ => 1) := by
      dominated
      done
  fail_if_success
    have : Dominated a (fun n => (n + 1) ^ 2) := by
      dominated
      done
  trivial

-- Guards the same for statements of the list that bound each other, which degree synthesis reads
-- as upper bounds.
example (a b : ℕ → ℕ) (_h1 : ∀ n, a n ≤ b n) (_h2 : ∀ n, b n ≤ a n) : True := by
  fail_if_success
    have : Dominated (fun n => a n * a n) (fun n => (n + 1) ^ 2) := by
      dominated [_h1, _h2]
      done
  trivial

-- Guards the failures found while a comparison is cut in this way: for the first summand, `_h1`
-- asks for `b` against `c`, where `h2` asks for `a` against `c` again and is cut, so `b` fails
-- there. That failure holds only because of the cut and is not kept: once `a` is settled by `h3`,
-- the second summand is closed through `h2`.
example (a b c : ℕ → ℕ) (_h1 : Dominated (fun n => a n) (fun n => b n))
    (h2 : Dominated (fun n => b n) (fun n => a n)) (h3 : Dominated (fun n => a n) c) :
    Dominated (fun n => a n + b n) c := by
  dominated

-- Guards differences that are facts of each other: a difference is compared as stated when a fact
-- is about it, and that comparison too fails where it is asked for again within itself.
example (a b c d : ℕ → ℕ) (_h1 : Dominated (fun n => a n - b n) (fun n => c n - d n))
    (_h2 : Dominated (fun n => c n - d n) (fun n => a n - b n)) : True := by
  fail_if_success
    have : Dominated (fun n => a n - b n) (fun n => n) := by
      dominated
      done
  fail_if_success
    have : IsPoly (fun n => n) (fun n => a n - b n) := by
      dominated
      done
  trivial

-- Guards a fact whose right side is a difference, now that what follows a fact is split like any
-- left side: where a complete proof is asked for, as after a fact, a difference whose minuend
-- cannot be compared is compared as a whole.
example (f : ℕ × ℕ → ℕ) (h : Dominated f (fun x => x.1 - x.2)) :
    Dominated f (fun x => x.1 - x.2 + 1) := by
  dominated

-- A maximum over a list is compared element by element, using membership.
example : Dominated (fun x : Bool × List Unit =>
    x.2.foldr (fun y s => max (1 + ⌜x⌝ₜ.size + ⌜y⌝ₜ.size) s) 0) (fun x => ⌜x⌝ₜ.size) := by
  dominated

-- Guards comparisons settled on a branch that is backtracked: the code of `x.1` is bounded by
-- `omega` for the first premise of a traversal rule whose other premise fails, and then compared
-- again as the second summand. The proof kept from the backtracked branch uses an auxiliary theorem
-- of `omega`, which backtracking keeps in the environment; were it removed, only the kernel would
-- notice.
example (f : List Bool × List Bool → Bool → List Bool)
    (hf : ∀ x : List Bool × List Bool, ⌜x.1.map (f x)⌝ₜ.size ≤ ⌜x⌝ₜ.size) :
    Dominated (fun x : List Bool × List Bool => ⌜x.1.map (f x)⌝ₜ.size + ⌜x.1⌝ₜ.size)
      (fun x => ⌜x⌝ₜ.size) := by
  dominated
  exact .of_le hf

-- A false comparison is left open rather than closed.
example : True := by
  fail_if_success
    have : Dominated (fun xs : List Bool => ⌜xs⌝ₜ.size * ⌜xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
      dominated
      done
  trivial

-- The target is never changed: an unprovable summand remains against the same target.
example (g : List Bool → ℕ) (hg : ∀ xs, 0 < g xs) (hle : ∀ xs, xs.length ≤ g xs) :
    Dominated (fun xs : List Bool => 1 + xs.length) g := by
  dominated
  guard_target = Dominated (fun xs : List Bool => xs.length) g
  exact Dominated.of_le hle

-- The right side is not rewritten, even where its encoded sizes could be expanded.
example (f : List Bool → ℕ) (hf : ∀ xs, f xs ≤ ⌜(xs, xs)⌝ₜ.size) :
    Dominated (fun xs : List Bool => 1 + f xs) (fun xs => ⌜(xs, xs)⌝ₜ.size) := by
  dominated
  guard_target = Dominated (fun xs : List Bool => f xs) (fun xs => ⌜(xs, xs)⌝ₜ.size)
  exact Dominated.of_le hf

-- Powers are compared through their bases, with a coefficient on the base.
example : Dominated (fun x : ℕ × ℕ => (2 * x.1 + x.2 + 1) ^ 3) (fun x => (x.1 + x.2 + 1) ^ 3) := by
  dominated

-- Guards degrees without coefficients: the base is within a multiple of `p.1.2 + 1` only through
-- the property of the input, and at the exponent 14 a coefficient as large as 8 on the base would
-- exceed the hidden witness `2 ^ 40` if it were carried.
example : Dominated (fun p : {p : ℕ × ℕ // p.1 ≤ 2 * p.2 + 1} => p.1.1 ^ 14)
    (fun p => (p.1.2 + 1) ^ 14) := by
  dominated

-- Guards upper bounds from the property of a subtype input: a variable bounded by a product has the
-- degree of the product.
example : Dominated (fun p : {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.1 * p.2.2} => p.1.1)
    (fun p => (p.1.2.1 + p.1.2.2 + 1) ^ 2) := by
  dominated

-- Guards the same through a conjunction, as subtype properties often are: the factor bounded by
-- `c ^ 2` has degree 2, and the degrees of the factors add up to 3.
example : Dominated (fun p : {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.2 + 1 ∧ p.2.1 ≤ (p.2.2 + 1) ^ 2} =>
    p.1.1 * p.1.2.1) (fun p => (p.1.2.2 + 1) ^ 3) := by
  dominated

/-- A right side whose unfolding has a power. -/
def cubeAbove (x : ℕ) : ℕ := (x + 1) ^ 3 + x

theorem cubeAbove_eq (x : ℕ) : cubeAbove x = (x + 1) ^ 3 + x := rfl

-- Guards reading the right side through the definitions of the list for its powers, without
-- rewriting it.
example : Dominated (fun x : ℕ => x ^ 2) cubeAbove := by
  dominated [cubeAbove]

-- Records a limit of the current design: the right side is read for its powers through the
-- definitions of the list, not through equations about it. When this starts to succeed, the
-- documented limits change.
example : True := by
  fail_if_success
    have : Dominated (fun x : ℕ => x ^ 2) cubeAbove := by
      dominated [cubeAbove_eq]
      done
  trivial

-- Records a limit of the current design: the bases are taken from the right side, not from a power
-- bounding it from below in a hypothesis.
example : True := by
  fail_if_success
    have : Dominated (fun p : {p : ℕ × ℕ // (p.1 + 1) ^ 3 ≤ p.2} => p.1.1 ^ 2)
        (fun p => p.1.2) := by
      dominated
      done
  trivial

-- Guards degree synthesis: the degrees of the factors add, with no coefficient to keep.
example : Dominated (fun x : ℕ × ℕ × ℕ => x.1 * x.2.1 * x.2.2)
    (fun x => (x.1 + x.2.1 + x.2.2 + 1) ^ 3) := by
  dominated

-- Guards products and powers of powers, whose factors are not linear in the base.
example : Dominated (fun x : ℕ => (x + 1) ^ 2 * (x ^ 2) ^ 3) (fun x => (x + 1) ^ 8) := by
  dominated

-- Guards degrees without coefficients: the coefficient `8 ^ 14` would exceed the hidden witness.
example : Dominated (fun x : ℕ => (8 * x + 1) ^ 14) (fun x => (x + 1) ^ 14) := by
  dominated

-- Guards degrees from `Dominated` hypotheses, of any size.
example (f g : ℕ → ℕ) (hf : Dominated f (fun x => (x + 1) ^ 2))
    (hg : Dominated g (fun x => (x + 1) ^ 3)) :
    Dominated (fun x => f x * g x) (fun x => (x + 1) ^ 5) := by
  dominated

-- Guards results kept by prover: degree synthesis for the first summand asks for `u n` against the
-- right side by the pointwise step alone, which fails. That failure is not the failure of the
-- second summand, which the fact closes.
example (u : ℕ → ℕ) (h : Dominated u (fun n => n ^ 2 + 1)) (hp : ∀ n, u n * u n ≤ n ^ 2 + 1) :
    Dominated (fun n => u n * u n + u n) (fun n => n ^ 2 + 1) := by
  dominated
  exact .of_le hp

-- Guards degrees from statements of the list: `f x` has the degree of its bound `x * x`.
example (f : ℕ → ℕ) (hf : ∀ x, f x ≤ x * x) :
    Dominated (fun x => f x * x) (fun x => (x + 1) ^ 3) := by
  dominated [hf]

-- Guards reading a comparison through linear forms: `p.1 + 1 ≤ p.2 * p.2` bounds `p.1`.
example : Dominated (fun p : {p : ℕ × ℕ // p.1 + 1 ≤ p.2 * p.2} => p.1.1)
    (fun p => (p.1.2 + 1) ^ 2) := by
  dominated

-- Guards bases taken from powers within the terms of the right side.
example : Dominated (fun x : ℕ × ℕ => x.1 * x.1) (fun x => max ((x.1 + 1) ^ 2) x.2) := by
  dominated

-- Guards cases on the condition of an `if`: on its part, the condition bounds the factor.
example : Dominated (fun x : ℕ × ℕ => if x.1 ≤ x.2 then x.1 * x.1 else 0)
    (fun x => (x.2 + 1) ^ 2) := by
  dominated

-- Guards the second pass: the product of the first two factors is bounded as a whole, while each
-- factor alone has degree 1.
example : Dominated (fun p : {p : ℕ × ℕ × ℕ // p.1 * p.2.1 ≤ p.2.2} => p.1.1 * p.1.2.1 * p.1.2.2)
    (fun p => (p.1.1 + p.1.2.1 + p.1.2.2 + 1) ^ 2) := by
  dominated

-- Guards the second pass for a power: `x ^ 2` is bounded as a whole by `y`, while `x` alone, of
-- degree 1/2, counts as degree 1.
example : Dominated (fun p : {p : ℕ × ℕ // p.1 ^ 2 ≤ p.2} => p.1.1 ^ 2 * p.1.2)
    (fun p => (p.1.2 + 1) ^ 2) := by
  dominated

-- Guards the second pass for a difference, whose subtrahend splitting drops.
example : Dominated (fun p : {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.1 + p.2.2} => (p.1.1 - p.1.2.1) ^ 2)
    (fun p => (p.1.2.2 + 1) ^ 2) := by
  dominated

-- Guards a positive constant on the right side: with no power there to take degrees against, the
-- power of a bounded code is split as a polynomial in the constant.
example : Dominated (fun i : Fin 3 => ⌜i⌝ₜ.size ^ 2) (fun _ => 1) := by
  dominated

-- Guards the polynomial growths among the hypotheses against a constant right side, which is
-- compared as an `IsPoly` goal: a polynomial growth of a bounded argument is bounded.
example (T c : ℕ → ℕ) (hT : IsPoly (fun n => n) T) (hc : Dominated c (fun _ => 1)) :
    Dominated (fun n => T (c n)) (fun _ => 1) := by
  dominated

/-- A function whose growth is known only through `isPoly_square`. -/
def square (n : ℕ) : ℕ := n ^ 2

theorem isPoly_square : IsPoly (fun n : ℕ => n) square :=
  ⟨2, .of_le fun n => Nat.pow_le_pow_left (Nat.le_succ n) 2⟩

-- Guards a constant right side written with a power, which is still compared as a constant.
example (T c : ℕ → ℕ) (hT : IsPoly (fun n => n) T) (hc : Dominated c (fun _ => 1)) :
    Dominated (fun n => T (c n)) (fun _ => 2 ^ 2) := by
  dominated

-- Guards the same for a statement `IsPoly r T` of the list, which a `Dominated` goal reads there
-- only.
example : Dominated (fun i : Fin 3 => square i.val) (fun _ => 1) := by
  dominated [isPoly_square]

-- Without the statement the growth of `square` is unknown.
example : True := by
  fail_if_success
    have : Dominated (fun i : Fin 3 => square i.val) (fun _ => 1) := by
      dominated
      done
  trivial

-- Records the provisional treatment of a `match` on a pattern, whose variable `a` degree synthesis
-- cannot see: it is compared pointwise with facts about products and powers.
example : Dominated (fun x : Option (List Bool) × List Bool =>
      match x.1 with | some a => a.length * x.2.length | none => 0)
    (fun x => ⌜x⌝ₜ.size ^ 2) := by
  dominated

-- Guards a `match` in the condition of an `if`: it binds no variable of the branches, so the `if`
-- is split by cases on its condition.
example : IsPoly (fun xs : List Bool => xs.length)
    (fun xs : List Bool => if (match xs with | true :: _ => true | _ => false) then 1
      else xs.length ^ 2) := by
  dominated

-- Guards an `if` under a binder: in the function of a `List.foldr`, its condition depends only on
-- the input but its branches depend on the bound variables. The cases on its condition settle it
-- there too (the next two examples); here neither part is known to be polynomial, so the summand
-- is left as a goal, as stated, and the search ends at once.
example (hf : ∀ xs : List Bool,
      xs.foldr (fun _ n => if xs.length = 3 then n + 1 else n + 2) 0 ≤ 2 * xs.length) :
    IsPoly (fun xs : List Bool => xs.length)
      (fun xs => xs.foldr (fun _ n => if xs.length = 3 then n + 1 else n + 2) 0) := by
  dominated
  exact IsPoly.of_dominated IsPoly.refl (.of_le_mul 2 hf)

-- Guards the same `if` when its parts are known: each part is one of the polynomial growths given.
example (h1 : IsPoly (fun xs : List Bool => xs.length) (fun xs => xs.foldr (fun _ n => n + 1) 0))
    (h2 : IsPoly (fun xs : List Bool => xs.length) (fun xs => xs.foldr (fun _ n => n + 2) 0)) :
    IsPoly (fun xs : List Bool => xs.length)
      (fun xs => xs.foldr (fun _ n => if xs.length = 3 then n + 1 else n + 2) 0) := by
  dominated

-- The same for an `if` that binds a proof of its condition.
example (h1 : IsPoly (fun xs : List Bool => xs.length) (fun xs => xs.foldr (fun _ n => n + 1) 0))
    (h2 : IsPoly (fun xs : List Bool => xs.length) (fun xs => xs.foldr (fun _ n => n + 2) 0)) :
    IsPoly (fun xs : List Bool => xs.length)
      (fun xs => xs.foldr (fun _ n => if _h : xs.length = 3 then n + 1 else n + 2) 0) := by
  dominated

-- Guards an `if` on which the type of a later argument depends, which rewriting the `if`s one by
-- one cannot reach: on each part the decidability instance is replaced in every `if` on the
-- condition at once, in that type as well.
example (v : (k : ℕ) → Fin (k + 1) → ℕ) :
    IsPoly (fun n : ℕ => n) (fun n : ℕ => v (if n < 3 then 1 else 2) 0 ^ 2) := by
  dominated

-- Guards an instance that occurs outside the `if`s as well, in `decide`, with a proof depending
-- on it there: only the `if`s on the condition have it replaced.
example (hd : ∀ n, decide (n < 5) = true → n < 7) (w : (n : ℕ) → n < 7 → ℕ)
    (hw : ∀ n h, w n h ≤ n) :
    Dominated (fun n : ℕ => (if n < 5 then n else n * n) *
        (if h : decide (n < 5) = true then w n (hd n h) else 0))
      (fun n => (n + 1) ^ 3) := by
  dominated [hw]

-- Records a limit of the current design: an `if` that a proof depends on is not settled, since
-- replacing its instance there does not type check. The cases are then not taken, and the summand
-- is left open at once.
example (_v : Fin 5 → ℕ) (_h : ∀ n, (if n < 3 then 1 else 2) < 5) : True := by
  fail_if_success
    have : IsPoly (fun n : ℕ => n) (fun n => _v ⟨if n < 3 then 1 else 2, _h n⟩ ^ 2) := by
      dominated
      done
  trivial

-- Records a limit of the current design: one base is used at a time, so a power of a sum of two
-- bases is not compared with the sum of their powers. When this starts to succeed, the documented
-- limits change.
example : True := by
  fail_if_success
    have : Dominated (fun p : ℕ × ℕ => (p.1 + p.2) ^ 2)
        (fun p => (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2) := by
      dominated
      done
  trivial

-- Records a limit of the current design: a product of two bases is not compared with the sum of
-- their squares.
example : True := by
  fail_if_success
    have : Dominated (fun p : ℕ × ℕ => p.1 * p.2) (fun p => (p.1 + 1) ^ 2 + (p.2 + 1) ^ 2) := by
      dominated
      done
  trivial

-- Records a limit of the current design: an atom bounded by a constant still has degree 1.
example : True := by
  fail_if_success
    have : Dominated (fun x : Bool × ℕ => ⌜x.1⌝ₜ.size * x.2 * x.2) (fun x => (x.2 + 1) ^ 2) := by
      dominated
      done
  trivial

-- Records a limit of the current design: at the top level, splitting keeps only the minuend of a
-- difference that is neither the target nor a fact, and leaves it as the goal.
example : True := by
  fail_if_success
    have : Dominated (fun p : {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.1 + p.2.2} => p.1.1 - p.1.2.1)
        (fun p => p.1.2.2 + 1) := by
      dominated
      done
  trivial

-- Guards three levels of a computed sum against a linear bound in the code size: the facts about
-- the code of a sum (`size_encode_nat_add_le`) are instantiated at the terms of the goal and, for
-- three rounds, at the terms that these instances bring in.
example : Dominated (fun x : ℕ × ℕ => ⌜x.1 + x.2 + x.1 + x.2⌝ₜ.size) (fun x => ⌜x⌝ₜ.size) := by
  dominated

-- Records a limit of the current design (plan W135): one level more needs a fourth round, and the
-- goal is left open. A polynomial bound (`IsPoly`) is not affected. When this starts to succeed,
-- the documented limit changes.
example : True := by
  fail_if_success
    have : Dominated (fun x : ℕ × ℕ => ⌜x.1 + x.2 + x.1 + x.2 + x.1⌝ₜ.size)
        (fun x => ⌜x⌝ₜ.size) := by
      dominated
      done
  trivial

/-- Named fields of a derived structure. -/
@[tree_encoding]
structure Pair where
  /-- The first list. -/
  first : List Bool
  /-- The second list. -/
  second : List Bool

-- A derived structure input is split into its fields.
example : Dominated (fun x : Pair => ⌜x.first⌝ₜ.size + x.second.length) (fun x => ⌜x⌝ₜ.size) := by
  dominated

-- A table sum is bounded entry by entry, each entry multiplied by the table length.
example : Dominated (fun n : ℕ => ((List.finRange n).map fun i : Fin n => ⌜(i : ℕ)⌝ₜ.size).sum)
    (fun n => (n + 1) ^ 2) := by
  dominated

-- Guards the goals left when a `HasProgramIn` is proved from its definition: its properties
-- applied to the budgets, beta redexes of `Dominated`.
example {f : ℕ → ℕ} {p : Value → Code Value} {b : Bounds ℕ} (hb : Implements p f b)
    (ht : ∀ x, b.time x ≤ x) (hp : ∀ x, b.peak x ≤ x) :
    HasProgramIn f p IsO(fun x => x + 1) IsO(fun x => x + 1) := by
  refine ⟨b, hb, ?_, ?_⟩
  · dominated [ht]
  · dominated [hp]

-- Guards metadata on the left side: the sum under `no_index` is still split, and its product
-- compared by degree.
example : Dominated (fun x : ℕ × ℕ => no_index (x.1 * x.1 + x.2))
    (fun x => (x.1 + 1) ^ 2 + x.2) := by
  dominated

-- Guards a maximum on the right side: in the pointwise step it is a variable bounded below by
-- its parts, so `omega` splits no cases for it; a maximum on the left is still compared with it.
example : Dominated (fun x : ℕ × ℕ => 2 * max x.1 x.2 + x.1) (fun x => max x.1 (max x.2 1)) := by
  dominated

-- Records the exception: a right side that subtracts does not grow with its maxima, so they are
-- left to `omega` as they are.
example : Dominated (fun x : ℕ × ℕ => x.1) (fun x => 2 * max x.1 x.2 - max x.1 x.2) := by
  dominated

-- Guards the code of a value of a subtype written with its proof: it is rewritten to the code of
-- the value, so a registered size fact about the value applies under the constructor. Here the
-- fact is the quadratic size of a range.
example : IsPoly (fun xs : List ℕ => ⌜xs⌝ₜ.size)
    fun xs => ⌜(⟨List.range xs.length, trivial⟩ : {_l : List ℕ // True})⌝ₜ.size := by
  dominated

/-- A closed table of numbers, irreducible: its entries are bounded only through its size. -/
@[irreducible] def numTable : FinVector ℕ 4 := .ofFn ![3, 1, 4, 1]

-- Guards reading an entry of a closed table: the lookup is normalized to `some (numTable.get i)`,
-- whose size is read through the registered equation `size_encode_option_some`, and the entry is
-- bounded by the size of the table, a constant.
example : IsPoly (fun x : List Bool × Fin 4 => x.1.length)
    (fun x => ⌜numTable.toList[x.2.val]?⌝ₜ.size) := by
  dominated

-- Records the current situation of `some`: its size is known as a size fact, in the pointwise
-- step and for upper bounds, but splitting and the traversal rules do not see through it, so the
-- rule for the code of a mapped list does not apply. When this starts to succeed, the documented
-- limits change.
example (_f : Bool → Bool) : True := by
  fail_if_success
    have : Dominated (fun xs : List Bool => ⌜some (xs.map _f)⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size) := by
      dominated
      done
  trivial

-- A traversal rule is found through an index on the growth it compares, read from the `fun` of
-- its conclusion when it is registered. Records the requirement: a conclusion about a growth that
-- is not written as a `fun` cannot be indexed and is rejected.
private theorem notFun {f g : ℕ → ℕ} (h : Dominated f g) : Dominated f g := h

/-- error: `dominated_traversal` expects the growth compared to be a `fun` -/
#guard_msgs in
attribute [local dominated_traversal] notFun

end ComplexityTest.SourceTranslation.GrowthTactic
