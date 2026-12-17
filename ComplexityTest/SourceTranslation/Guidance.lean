/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Fintype
import ComplexityTest.TreeRun

noncomputable section

namespace ComplexityTest.SourceTranslation.Guidance

theorem reverse_eq_reverse_reverse_reverse :
    List.reverse (α := Bool) = fun xs => xs.reverse.reverse.reverse := by
  funext xs; simp

open Complexity TreeProgram in
theorem hasProgramIn_reverseThrice : Source.HasProgramIn (List.reverse (α := Bool)) hole(⊢ program)
    IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programReverseThrice
  rw [reverse_eq_reverse_reverse_reverse]
  fill_hole program in source_fun_prop

-- Records that a second program of a function the library selects one for is accepted: a
-- registration is not checked for duplicates, which is left to review. This one is stated on
-- `Bool`, so it is tried before the library's general one, as a more specific instance is,
-- whichever is registered later (recorded after `ReverseByCases` below); its program reverses
-- three times. (Of two at the same pattern the later one is used: `ReverseByCases` below and
-- `preciseIdentity` in `SourceTranslation/Asymptotics`.) It stays before
-- `open Complexity TreeProgram.Source` below (plan W71): such a registration was once accepted
-- while translations went on using the library's program; the call here, where that namespace is
-- not open, uses the new one. It is local, so that the rest of the file keeps the library's
-- program.
section
attribute [local program] hasProgramIn_reverseThrice

open Complexity TreeProgram in
example := (by source_fun_prop : Source.Internal.HasProgramInO (List.reverse (α := Bool))
  (fun v => List.Code.reverse v >>= List.Code.reverse >>= List.Code.reverse) _ _)
end

end ComplexityTest.SourceTranslation.Guidance

open Complexity TreeProgram.Source
open TreeProgram.Source.Internal (HasProgramInO)

namespace ComplexityTest.SourceTranslation.Guidance

def userReverse {α : Type*} : List α → List α
  | [] => []
  | x :: xs => userReverse xs ++ [x]

theorem userReverse_eq {α : Type*} : userReverse (α := α) = List.reverse := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [userReverse, ih]

private def reverseByCases (xs : List Bool) := match xs with
  | [] => []
  | x :: xs => (x :: xs).reverse

example := (by source_fun_prop [reverseByCases] : HasProgramInO reverseByCases _ _ _)

-- Guards a replacement of the source alone, written as a rewrite of the goal before the
-- translation: listed, the equation would also rewrite the `reverse` that `reverseByCases` calls,
-- again and again, and the translation fails or does not end (see the records below).
example : HasProgramInO (List.reverse (α := Bool)) hole(⊢ program) (fun xs => ⌜xs⌝ₜ.size)
    (fun xs => ⌜xs⌝ₜ.size) := by
  have h : List.reverse = reverseByCases := by funext xs; cases xs <;> simp [reverseByCases]
  rw [h]
  fill_hole program in source_fun_prop [reverseByCases]

theorem hasProgramIn_userReverse {α : Type*} [UniqueEncoding Tree α] :
    HasProgramIn (userReverse (α := α)) hole(⊢ program) IsO(fun xs => ⌜xs⌝ₜ.size)
      IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programUserReverse
  fill_hole program in source_fun_prop [userReverse_eq]

section
attribute [local program] hasProgramIn_userReverse

example {α : Type*} [UniqueEncoding Tree α] := (by source_fun_prop : HasProgramInO
    (fun x : List α × Option (List α) =>
      match x.2 with | none => x.1 | some xs => userReverse xs) _ _ _)
end

-- A local choice does not leak outside its section.
example : True := by
  fail_if_success
    have := (by source_fun_prop : HasProgramInO (userReverse (α := Bool)) _ _ _)
  trivial

def retain (xs : List Bool) := xs

theorem hasProgramIn_retainSlow :
    HasProgramIn retain hole(⊢ program) IsO(fun xs => ⌜xs⌝ₜ.size + ⌜xs.reverse⌝ₜ.size)
    IsO(fun xs => max ⌜xs⌝ₜ.size ⌜xs.reverse⌝ₜ.size) := by
  abstract_hole program using programRetainSlow
  have h (xs : List Bool) : retain xs = xs.reverse.reverse := by simp [retain]
  fill_hole program in source_fun_prop [h]

-- The source equation does not optimize away the expressly selected program.
example : programRetainSlow = fun v => List.Code.reverse v >>= List.Code.reverse := rfl

section
attribute [local program] hasProgramIn_retainSlow

example := (by source_fun_prop : HasProgramInO retain programRetainSlow _ _)
end

example := (by source_fun_prop [retain] : HasProgramInO retain (fun v => pure v) _ _)

-- Guards that an entry the translation does not use is an error.
/-- error: source translation: `retain` is not used -/
#guard_msgs in
example := (by source_fun_prop [retain] : HasProgramInO (List.reverse (α := Bool)) _ _ _)

-- Guards that a listed equation with a hypothesis, which the call does not determine, does not
-- apply: here `retain` is unfolded instead, and the equation is not used.
/-- error: source translation: `_h` is not used -/
#guard_msgs in
example (_h : ∀ xs : List Bool, xs ≠ [] → retain xs = xs.reverse.reverse) :=
  (by source_fun_prop [_h, retain] : HasProgramInO retain (fun v => pure v) _ _)

-- Guards that a listed equation whose instance is not found at the call does not apply, as with
-- `simp`, instead of stopping the translation: `Bool` is not a subsingleton, so `reverse` keeps
-- its selected implementation, and the equation is not used.
/-- error: source translation: `_h` is not used -/
#guard_msgs in
example (_h : ∀ {α : Type} [Subsingleton α] (xs : List α), xs.reverse = xs) :=
  (by source_fun_prop [_h] : HasProgramInO (List.reverse (α := Bool)) _ _ _)

-- Guards that a definition listed twice is an error. (The entry reported is the later one; the
-- message does not show which.)
/-- error: source translation: `retain` is not used -/
#guard_msgs in
example := (by source_fun_prop [retain, retain] : HasProgramInO retain (fun v => pure v) _ _)

def andFirst (a b : Bool) : Bool := a && b

def andSwapped (a b : Bool) : Bool := b && a

theorem andFirst_eq_andSwapped : andFirst = andSwapped := by
  funext a b
  exact Bool.and_comm a b

-- Guards that a listed equation of functions is used at all their arguments: this one rewrites the
-- call `andFirst x.1 x.2` of two arguments. Used at one argument only, it would match no call, and
-- `andFirst` would be reported as lacking an implementation.
example := (by source_fun_prop [andFirst_eq_andSwapped, andSwapped] :
  HasProgramInO (fun x : Bool × Bool => andFirst x.1 x.2) _ _ _)

-- Records what an equation that leads back to its own left side gives, since it is applied at
-- every call it matches, those of its right side included. Where the search returns to a source
-- under way, the failure names the right side that returned there and shows the path.
/--
error: source translation: no implementation for the right side of a listed equation, `fun x => x.1 && x.2`
source path: fun x => x.1 && x.2 → fun x => x.2 && x.1
-/
#guard_msgs in
example := (by source_fun_prop [Bool.and_comm] :
  HasProgramInO (fun x : Bool × Bool => x.1 && x.2) _ _ _)

-- Where each rewriting gives a larger source directly, the recursion depth ends it, as it ends
-- `simp` with such an equation. Before this bound the translation went on until the heartbeat
-- limit, with gigabytes of memory in use by then. An equation that returns to its left side
-- through a listed definition with a `match` is not covered: each round nests one more `match`,
-- and deeply nested matches are slow on their own (plan W121).
/-- error: maximum recursion depth has been reached -/
#guard_msgs (substring := true) in
example (h : ∀ xs : List Bool, xs.reverse = xs.reverse.reverse.reverse) :=
  (by source_fun_prop [h] : HasProgramInO (List.reverse (α := Bool)) _ _ _)

-- Source automation leaves unrelated proof goals alone.
example : HasProgramInO (userReverse (α := Bool)) hole(⊢ program) (fun xs => ⌜xs⌝ₜ.size)
    (fun xs => ⌜xs⌝ₜ.size) ∧ True := by
  constructor
  · fill_hole program in source_fun_prop [userReverse_eq]
  · trivial

namespace ReverseByCases

def userReverse {α : Type*} (xs : List α) := match xs with
  | [] => []
  | x :: xs => xs.reverse ++ [x]

theorem reverse_eq {α : Type*} : List.reverse (α := α) = userReverse := by
  funext xs
  cases xs <;> simp [userReverse]

end ReverseByCases

-- The chosen interpretation states its own growth. A replacement of the source alone is a rewrite
-- of the goal: listed, `ReverseByCases.reverse_eq` would also rewrite the `reverse` that
-- `ReverseByCases.userReverse` calls, again and again.
theorem hasProgramIn_customReverse {α : Type*} [UniqueEncoding Tree α] :
    HasProgramIn (List.reverse (α := α)) hole(⊢ program)
      IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programCustomReverse
  rw [ReverseByCases.reverse_eq]
  fill_hole program in source_fun_prop [ReverseByCases.userReverse]

namespace ReverseByCases

-- Records that a function the library selects a program for gets a second one in a scope of its
-- own: a registration is not checked for duplicates, which is left to review. Where the scope is
-- open, a call uses the later registration, this one (checked below with `programCustomReverse`).
attribute [scoped program] hasProgramIn_customReverse

end ReverseByCases

-- With the scoped registration of `hasProgramIn_customReverse` open, a call of `List.reverse` uses
-- its program, not the library's.
open scoped ReverseByCases in
example := (by source_fun_prop : HasProgramInO (List.reverse (α := Bool)) programCustomReverse _ _)

-- Records that of two registrations matching a call, the more specific one, reached through the
-- key `Bool` rather than a variable, is tried first whichever is registered later, as instance
-- search tries a more specific instance first: `hasProgramIn_reverseThrice`, stated on `Bool` and
-- registered first, is used rather than the general `hasProgramIn_customReverse` registered after
-- it. Its program reverses three times.
section
attribute [local program] hasProgramIn_reverseThrice
attribute [local program] hasProgramIn_customReverse

example := (by source_fun_prop : HasProgramInO (List.reverse (α := Bool))
  (fun v => List.Code.reverse v >>= List.Code.reverse >>= List.Code.reverse) _ _)
end

-- A local implementation stated with `HasProgramIn` chooses it at a call.
example {α : Type*} [UniqueEncoding Tree α]
    (_h : HasProgramIn (List.reverse (α := α)) programCustomReverse IsO(fun xs => ⌜xs⌝ₜ.size)
      IsO(fun xs => ⌜xs⌝ₜ.size)) :=
  (by source_fun_prop : HasProgramInO (List.reverse (α := α)) programCustomReverse _ _)

example := (by source_fun_prop : HasProgramInO (List.reverse (α := Bool)) List.Code.reverse _ _)

-- A local function implemented by a `HasProgramIn` hypothesis is composed as with a `HasProgramInO`
-- one: within `IsO` with the stated growths.
example {h : List Bool → List Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (_h : HasProgramIn h program IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size)) :
    HasProgramIn (fun xs : List Bool => h xs.reverse) hole(program ⊢ composed)
      IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole composed in source_fun_prop

-- Under a polynomial growth the composition uses the chosen growths `h.time`, `h.peak`; the
-- polynomial goal follows when the size of the intermediate value is known, here that of a
-- reversal.
example {h : List Bool → List Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (_h : HasProgramIn h program (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size)) :
    HasProgramIn (fun xs : List Bool => h xs.reverse) hole(program ⊢ composed)
      (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole composed in source_fun_prop

-- Records a limit: the size of a value computed by another polynomial implementation is not
-- derived, so `IsPoly (⌜·⌝ₜ.size) fun x => g.time x + h.time (g x)` is left. When this starts to
-- succeed, the size of an intermediate value follows from the peak of its implementation.
example {g h : List Bool → List Bool}
    {pg ph : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (_g : HasProgramIn g pg (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size))
    (_h : HasProgramIn h ph (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size)) :
    True := by
  fail_if_success
    have : HasProgramIn (fun xs : List Bool => h (g xs)) hole(pg, ph ⊢ composed)
        (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size) := by
      fill_hole composed in source_fun_prop
      done
  trivial

-- Guards a hypothesis with a time within `IsO` and a polynomial peak: the composition uses the
-- stated time growth and the chosen peak growth `hg.peak`.
example {g : List Bool → List Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (hg : HasProgramIn g program IsO(fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size)) :
    HasProgramInO (fun xs : List Bool => g xs.reverse) hole(program ⊢ composed)
      (fun xs => ⌜xs⌝ₜ.size) (fun xs => max ⌜xs⌝ₜ.size (hg.peak xs.reverse)) := by
  fill_hole composed in source_fun_prop

-- Guards the converse hypothesis: the chosen time growth `hg.time` and the stated peak growth.
example {g : List Bool → List Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (hg : HasProgramIn g program (IsPoly fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size)) :
    HasProgramInO (fun xs : List Bool => g xs.reverse) hole(program ⊢ composed)
      (fun xs => ⌜xs⌝ₜ.size + hg.time xs.reverse) (fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole composed in source_fun_prop

def retainMixed (xs : List Bool) := xs

-- Guards a goal with a time within `IsO` and a polynomial peak.
theorem hasProgramIn_retainMixed : HasProgramIn retainMixed hole(⊢ program)
    IsO(fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programRetainMixed
  fill_hole program in source_fun_prop [retainMixed]

-- Guards a registration with a time within `IsO` and a polynomial peak: a call uses the stated
-- time growth.
attribute [local program] hasProgramIn_retainMixed in
example : HasProgramIn (fun xs : List Bool => retainMixed xs.reverse) hole(⊢ program)
    IsO(fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop

-- Guards a goal with a polynomial time and a peak within `IsO`.
example : HasProgramIn (List.reverse : List Bool → List Bool) hole(⊢ program)
    (IsPoly fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in model_fun_prop

-- Guards growth bounds left as placeholders, as written to see the translated growths.
example := (by source_fun_prop :
  HasProgramIn (List.reverse : List Bool → List Bool) _ IsO(_) IsO(_))

-- Guards a growth property that always holds: it leaves no goal.
example : HasProgramIn (List.reverse : List Bool → List Bool) hole(⊢ program)
    IsO(fun xs => ⌜xs⌝ₜ.size) (fun _ => True) := by
  fill_hole program in source_fun_prop

-- Guards the tags of the polynomial goals: `time` and `peak`, as for the comparisons under `IsO`.
example : HasProgramIn (List.reverse : List Bool → List Bool) hole(⊢ program)
    (IsPoly fun xs => ⌜xs⌝ₜ.size) (IsPoly fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop (disch := skip)
  case time => dominated
  case peak => dominated

/-- Linear growth, through a reducible definition. -/
abbrev IsLinear (t : List Bool → ℕ) : Prop := Dominated t fun xs => ⌜xs⌝ₜ.size

/-- Growth polynomial in the code size, through a reducible definition. -/
abbrev IsPolySize (t : List Bool → ℕ) : Prop := IsPoly (fun xs => ⌜xs⌝ₜ.size) t

-- Guards growth properties given through reducible definitions, in a hypothesis and in the goal:
-- the hypothesis's linear time growth is the stated one.
example {g : List Bool → List Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (_hg : HasProgramIn g program IsLinear IsPolySize) :
    HasProgramIn (fun xs : List Bool => g xs.reverse) hole(program ⊢ composed)
      IsLinear IsPolySize := by
  fill_hole composed in source_fun_prop

-- Guards the order of the goals left: `time` before `peak`, here a polynomial goal before a
-- comparison of the translation.
example : HasProgramIn (List.reverse : List Bool → List Bool) hole(⊢ program)
    (IsPoly fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => 2 * ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop (disch := skip)
  · show IsPoly _ _
    dominated
  · show Dominated _ _
    dominated

-- Records that growth properties left open are rejected. A proof cannot make a false statement
-- true, so the translation succeeds wrongly only by deciding an open part of the statement:
-- before this error, both properties left open became `IsPoly` in the code size, a statement the
-- user had not written. If this starts to succeed, the translation chooses a property again.
/--
error: source translation: the time growth property is left open; write `IsO(_)` to have the translated growth filled in
-/
#guard_msgs in
example := (by source_fun_prop :
  HasProgramIn (List.reverse : List Bool → List Bool) List.Code.reverse _ _)

/-- A growth property of no supported shape. -/
def Unconstrained (_t : List Bool → ℕ) : Prop := True

-- Records the error for a growth property of an unsupported shape; a definition that is not
-- reducible is not unfolded.
/--
error: source translation: unsupported time growth property `Unconstrained`; expected `IsO(T)`, `IsPoly s` or `fun _ => True`, also through reducible definitions
-/
#guard_msgs in
example : HasProgramIn (List.reverse : List Bool → List Bool) hole(⊢ program) Unconstrained
    IsO(fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop

def chosenReverse {α : Type*} : List α → List α := List.reverse

theorem chosenReverse_eq {α : Type*} : chosenReverse (α := α) = ReverseByCases.userReverse := by
  rw [← ReverseByCases.reverse_eq]; rfl

-- An implementation translated from the right-hand side of a listed equation is selected for
-- ordinary nested calls.
@[program] theorem hasProgramIn_chosenReverse {α : Type*} [UniqueEncoding Tree α] :
    HasProgramIn (chosenReverse (α := α)) hole(⊢ program) IsO(fun xs => ⌜xs⌝ₜ.size)
      IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programChosenReverse
  fill_hole program in source_fun_prop [chosenReverse_eq, ReverseByCases.userReverse]

example {α : Type*} [UniqueEncoding Tree α] := (by source_fun_prop : HasProgramInO
    (fun x : List α × Option (List α) =>
      match x.2 with | none => x.1 | some xs => chosenReverse xs) _ _ _)

attribute [program] hasProgramIn_userReverse

namespace Scoped

def custom (xs : List Bool) := xs
@[scoped program] theorem hasProgramIn_custom : HasProgramIn custom hole(⊢ program)
    IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programCustom
  have h (xs : List Bool) : custom xs = xs.reverse.reverse := by simp [custom]
  fill_hole program in source_fun_prop [h]

end Scoped

example := (by source_fun_prop [Scoped.custom] : HasProgramInO Scoped.custom (fun v => pure v) _ _)

open scoped Scoped in
example := (by source_fun_prop : HasProgramInO Scoped.custom Scoped.programCustom _ _)

theorem identity_eq : (id : List Bool → List Bool) = (fun xs => xs.reverse.reverse) := by
  funext xs; simp

section
@[local program] theorem hasProgramIn_slowIdentity : HasProgramIn (id : List Bool → List Bool)
    hole(⊢ program) IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programSlowIdentity
  rw [identity_eq]
  fill_hole program in source_fun_prop

example := (by source_fun_prop : HasProgramInO (id : List Bool → List Bool) programSlowIdentity _ _)
end

-- An unsupported replacement does not fall back to the supported original source.
example (_h : ∀ xs : List Nat, xs.reverse = xs.map Nat.factorial) : True := by
  fail_if_success
    have := (by source_fun_prop [_h] :
      HasProgramInO (List.reverse (α := Nat)) _ (fun xs => ⌜xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size))
  trivial

-- Guards that a function equality is not a registration: `[program]` takes named implementations
-- only, and an equation is listed in `source_fun_prop [...]` or proves an implementation.
/-- error: `program` expects a named implementation -/
#guard_msgs in
attribute [program] identity_eq

-- Guards the errors for a missing implementation: a class method without a selected one, here `+`
-- on indices, is not unfolded through its instance, also where it is the source function itself;
-- and a local function has no `HasProgramIn` hypothesis.
/-- error: source translation: `HAdd.hAdd` at `HAdd (Fin 3) (Fin 3) (Fin 3)` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun x : Fin 3 × Fin 3 => x.1 + x.2) _ _ _)

/-- error: source translation: `f` needs an implementation -/
#guard_msgs (substring := true) in
example (f : ℕ → ℕ) := (by source_fun_prop : HasProgramInO (fun n : ℕ => f n) _ _ _)

-- Guards that a parameter used as a constant needs no implementation (plan W88);
-- `TreeMachine.fp_option_elim` passes its default so.
example {γ : Type*} [UniqueEncoding Tree γ] (b : γ) :=
  (by source_fun_prop : HasProgramInO (fun _ : Bool => b) _ _ _)

-- Records a limit (plan W89): `Option.elim` has no selected implementation, also when the function
-- applied to the value has a local one, so `TreeMachine.fp_option_elim` translates a `match` given
-- by a listed equation. If this starts to succeed, the equation is no longer needed.
/-- error: source translation: `Option.elim` needs a selected implementation -/
#guard_msgs (substring := true) in
example {α : Type*} [UniqueEncoding Tree α] {f : α → Bool}
    {program : TreeProgram.Value → TreeProgram.Code TreeProgram.Value}
    (_hf : HasProgramIn f program (IsPoly fun x => ⌜x⌝ₜ.size) (IsPoly fun x => ⌜x⌝ₜ.size)) :=
  (by source_fun_prop : HasProgramInO (fun o : Option α ↦ o.elim false f) _ _ _)

-- Records a limit (plan W90): `bif` (`cond`) has no selected implementation, unlike `if`. If this
-- starts to succeed, `cond` is translated as `if` is.
/-- error: source translation: `cond` needs a selected implementation -/
#guard_msgs (substring := true) in
example {α : Type*} [UniqueEncoding Tree α] :=
  (by source_fun_prop : HasProgramInO (fun y : α × Bool ↦ bif y.2 then some y.1 else none) _ _ _)

-- Records a limit (plan W91): `List.headD` has no selected implementation. `BitList.toTree` reads
-- the top of its stack by a program of its own with a `match`. If this starts to succeed, that
-- program is no longer needed.
/-- error: source translation: `List.headD` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun stack : List Tree => stack.headD .nil) _ _ _)

-- Records a limit (plan W87): a `match` on the result of a fold leaves the peak open, as the codes
-- of the pattern variables are not related to the result; the fold alone, and a `match` on the
-- input, are closed. `BitList.toTree` reads the top of its stack by a program of its own for this.
-- If this starts to succeed, that program is no longer needed.
/--
error: unsolved goals
case peak
-/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun xs : List Bool =>
    match xs.foldl (fun acc b => b :: acc) [] with | b :: _ => b | [] => false) _
  (fun xs => ⌜xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size))

/-! A class method is not unfolded through its instance, neither where it is called nor where it is
the source function itself, unless the user lists the method or an equation for it. -/

namespace MethodCall

@[tree_encoding]
structure Pt where
  x : Bool

instance : Max Pt := ⟨fun p q => ⟨p.x || q.x⟩⟩

-- Guards that a class method called without a selected implementation is rejected, though its
-- instance's field could be translated, and that the error names the type of its instance. The
-- method is on a type of this file, so no import can select an implementation for it.
/-- error: source translation: `max` at `Max Pt` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Pt × Pt) × Bool => (max x.1.1 x.1.2, x.2)) _ _ _)

end MethodCall

namespace InstanceBody

@[tree_encoding]
structure Foo where
  a : Bool

instance : BEq Foo := ⟨fun x y => x.a == y.a⟩

-- Guards that `==` on a type whose instance is written as a function body is not unfolded where
-- it is called: it needs an implementation of its own.
/-- error: source translation: `BEq.beq` at `BEq Foo` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : (Foo × Foo) × Bool => (x.1.1 == x.1.2) && x.2) _ _ _)

-- Guards a class method listed by its notation where it is the source itself, on a structure with
-- a `Bool` field: `(· == ·)` unfolds `==` at every instance, on `Foo` to the field of its instance
-- and on `Bool` in that field to `decide (x.1.a = x.2.a)`, which has a selected implementation
-- (`hasProgramIn_boolEq`). An equation for `==` on `Foo` alone unfolds that one instance
-- (`SourceTranslation/Arithmetic`, `hasProgramIn_fooBeq₁`).
theorem hasProgramIn_beq : HasProgramIn (fun x : Foo × Foo => x.1 == x.2) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBeq
  fill_hole program in source_fun_prop [(· == ·)]

-- Guards the hint where a listed method does not unfold, its instance being a variable: listing
-- it is not suggested again.
/--
error: source translation: `BEq.beq` needs a selected implementation (register one with `[program]`, or list an equation for it in `source_fun_prop [...]`: `BEq.beq` is listed, but does not unfold here)
-/
#guard_msgs in
example {α : Type} [UniqueEncoding Tree α] [BEq α] :=
  (by source_fun_prop [(· == ·)] : HasProgramInO (fun x : α × α => x.1 == x.2) _ _ _)

section
attribute [local program] hasProgramIn_beq

theorem hasProgramIn_beqAnd : HasProgramIn (fun x : (Foo × Foo) × Bool => (x.1.1 == x.1.2) && x.2)
    hole(⊢ program) IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBeqAnd
  fill_hole program in source_fun_prop

-- Guards that the call uses the implementation selected for `==` on `Foo`: the program of the
-- caller mentions `programBeq`. With the rejection above, the call is translated exactly when an
-- implementation is selected; using a selected implementation at a call is not new behaviour.
open Lean in
run_elab do
  let some program := ((← getEnv).find? ``programBeqAnd).bind (·.value?)
    | throwError "`programBeqAnd` has no value"
  unless program.getUsedConstants.contains ``programBeq do
    throwError "`programBeqAnd` does not call `programBeq`"

end

end InstanceBody

namespace InstanceField

@[tree_encoding]
structure Foo where
  a : Bool

def fooBeq (x y : Foo) : Bool := x.a == y.a

instance : BEq Foo := ⟨fooBeq⟩

-- Guards that the source `==` is not unfolded to the field of its instance, here the named
-- function `fooBeq`: the method itself needs a selected implementation.
/-- error: source translation: `BEq.beq` at `BEq Foo` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun x : Foo × Foo => x.1 == x.2) _ _ _)

end InstanceField

namespace FiniteFunction

def nand (a b : Bool) : Bool := !(a && b)

-- Guards `hasProgramIn_ofFintype` used as intended: a function on a finite type without a selected
-- implementation gets the program of its table where the implementation is listed, and a larger
-- source calling the function uses it. The peak is the size of the input, which the projections
-- read; the call of `nand` adds a constant.
theorem hasProgramIn_nandFst : HasProgramIn (fun x : Bool × Bool × List Bool => nand x.1 x.2.1)
    hole(⊢ program) IsO(fun _ => 1) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programNandFst
  fill_hole program in source_fun_prop [hasProgramIn_ofFintype fun x : Bool × Bool => nand x.1 x.2]

-- Guards that the translation above depends on the listed implementation: without it `nand` is not
-- translated.
/-- error: source translation: `nand` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : Bool × Bool × List Bool => nand x.1 x.2.1) _ _ _)

-- Guards that the program of a function on a finite type can be run: compiled to a tree machine,
-- on the code of each input it halts within 400 steps with the code of the value.
#guard [(false, false), (false, true), (true, false), (true, true)].all fun a =>
  let p := programOfFintype (fun x : Bool × Bool => nand x.1 x.2) .input
  let c := ComplexityTest.TreeRun.runFrom p.compile (p.compile.init ⌜a⌝ₜ) 400
  p.compile.halt c.1 && decide (c.2.regs 0 = ⌜nand a.1 a.2⌝ₜ)

-- Guards that the table of such a program is given by data: `decide_cbv` evaluates the order in
-- which it lists the inputs, here those of `Bool`.
example : listByCode Bool = [false, true] := by decide_cbv

-- Records a limit: `decide` does not evaluate that order, since `Finset.sort` sorts by a merge sort
-- defined by well-founded recursion. If this starts to succeed, `decide` reduces the order of the
-- inputs as well.
/-- error: Tactic `decide` failed to reduce -/
#guard_msgs (substring := true) in
example : listByCode Bool = [false, true] := by decide

end FiniteFunction

/-! A value over the request's parameters, the theorem's parameters and the `have`s before the
call, that holds data is written as its code, as a closed value is: its program depends on the
parameters (plan W88, W131). One mentioning only types, instances of encoding classes and proofs is
not, its program being the same at every type. -/

namespace ParameterValue

open TreeProgram

-- Guards that the count of a type given by an instance of a class with data, `FinEnum Q`, needs
-- no implementation, and that inside a constructor it is one constant of the assembly: the
-- program is stated, since pairing it with the input instead gives another program.
example {Q : Type} [FinEnum Q] :=
  (by source_fun_prop : HasProgramInO (fun _ : ℕ => FinEnum.card Q) _ _ _)

example {Q : Type} [FinEnum Q] := (by source_fun_prop :
  HasProgramInO (fun x : ℕ => (FinEnum.card Q, x))
    (fun v => Code.eval (Assembly.expr v.expression ((Assembly.const ⌜FinEnum.card Q⌝ₜ).pair
      (.read [])))) _ _)

-- Guards the values of a function parameter at closed arguments, here at the four pairs of
-- Booleans, each written as a constant (plan W120, the example of 2026-12-15).
example {β : Type} [UniqueEncoding Tree β] (f : Bool → Bool → β) := (by source_fun_prop :
  HasProgramInO (fun x : Bool × Bool =>
    match x.1, x.2 with
    | false, false => f false false
    | false, true => f false true
    | true, false => f true false
    | true, true => f true true) _ (fun _ => 1) (fun _ => 1))

-- Guards that a closed call of a parameter with a local implementation is a constant too, not
-- computed by that implementation; before 2026-12-17 it was (plan W88).
example (f : ℕ → ℕ) {pf : Value → Code Value}
    (_hf : HasProgramIn f pf IsO(fun n => ⌜n⌝ₜ.size) IsO(fun n => ⌜n⌝ₜ.size)) :=
  (by source_fun_prop : HasProgramInO (fun _ : ℕ => f 3) (fun _ => Code.eval (.ofTree ⌜f 3⌝ₜ)) _ _)

-- Guards that a program depending on a parameter is not taken by a hole that does not list it.
/-- error: source translation: the program depends on `k`, which the hole `program` does not list -/
#guard_msgs in
example (k : ℕ) : HasProgramInO (fun l : List Bool => (k, l)) hole(⊢ program) (fun _ => 1)
    (fun l => ⌜l⌝ₜ.size) := by
  fill_hole program in source_fun_prop

/-- Pairs a list with lists mentioning only its type. -/
def withNils {α : Type} (l : List α) : List (List α) × List α := ([ [] ], l)

/-- Pairs a list with a number. -/
def withNumber (k : ℕ) {α : Type} (l : List α) : ℕ × List α := (k, l)

/-- The count of the entries' type. -/
def cardOf {α : Type} [FinEnum α] (_ : List α) : ℕ := FinEnum.card α

-- Guards that a value mentioning only types is not written as a constant: its program is the same
-- at every type, which a hole without context takes.
theorem hasProgramIn_withNils {α : Type} [UniqueEncoding Tree α] :
    HasProgramIn (withNils : List α → _) hole(⊢ program) IsO(fun _ => 1)
      IsO(fun l => ⌜l⌝ₜ.size) := by
  abstract_hole program using programWithNils
  fill_hole program in source_fun_prop [withNils]

-- The programs of these two depend on their parameters: the number, and the instance.
theorem hasProgramIn_withNumber (k : ℕ) {α : Type} [UniqueEncoding Tree α] :
    HasProgramIn (withNumber k : List α → _) hole(k ⊢ program) IsO(fun _ => 1)
      IsO(fun l => ⌜l⌝ₜ.size) := by
  abstract_hole program using programWithNumber
  fill_hole program in source_fun_prop [withNumber]

theorem hasProgramIn_cardOf {α : Type} [inst : FinEnum α] [UniqueEncoding Tree α] :
    HasProgramIn (cardOf : List α → ℕ) hole(α, inst ⊢ program) IsO(fun _ => 1)
      IsO(fun _ => 1) := by
  abstract_hole program using programCardOf
  fill_hole program in source_fun_prop [cardOf]

section
attribute [local program] hasProgramIn_withNils hasProgramIn_withNumber hasProgramIn_cardOf

-- Guards that the implementations are used at a fixed type, and that of `withNils`, one program
-- at every type, also where the type depends on the input (`HasProgramInO.comp_codes`).
example (k : ℕ) := (by source_fun_prop :
  HasProgramInO (fun l : List (Fin 3) => (withNils l, withNumber k l, cardOf l)) _ _ _)

example := (by source_fun_prop :
  HasProgramInO (fun x : Σ n, List (Fin n) => withNils x.2) _ _ _)

-- Guards the error where the program depends on a number passed where the type depends on the
-- input: an implementation with one program at every type is needed, here one taking the number
-- in its input.
/--
error: source translation: `withNumber` needs a selected implementation with one program at every type: the type of its argument depends on the input here, and the program of the one selected depends on its parameters (register one with them in its input with `[program]`)
-/
#guard_msgs in
example := (by source_fun_prop :
  HasProgramInO (fun x : Σ n, List (Fin n) => withNumber x.1 x.2) _ _ _)

-- Records a limit: the same error where the number is the same at every input. The program at `5`
-- is one at every type, but the composition at codes does not take the implementation's
-- parameters. If this starts to succeed, such an implementation is used at a fixed number.
/--
error: source translation: `withNumber` needs a selected implementation with one program at every type
-/
#guard_msgs (substring := true) in
example := (by source_fun_prop :
  HasProgramInO (fun x : Σ n, List (Fin n) => withNumber 5 x.2) _ _ _)

-- Guards the error where the program depends on an instance of a class with data that varies with
-- the input, `FinEnum (Fin x.1)`: an implementation at each fixed index does not apply (plan W131).
/--
error: source translation: `cardOf` needs a selected implementation with the index in its input: the type of its argument depends on the input here, and an implementation at each fixed index does not apply (register one with `[program]`, or unfold it with `source_fun_prop [cardOf]`)
-/
#guard_msgs in
example := (by source_fun_prop : HasProgramInO (fun x : Σ n, List (Fin n) => cardOf x.2) _ _ _)

end

end ParameterValue

end ComplexityTest.SourceTranslation.Guidance
