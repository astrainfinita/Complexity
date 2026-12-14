/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
import Complexity.Tactic.TreeProgram.Primitives

noncomputable section

namespace ComplexityTest.SourceTranslation.Guidance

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
theorem reverse_eq_reverse_reverse_reverse :
    List.reverse (α := Bool) = fun xs => xs.reverse.reverse.reverse := by
  funext xs; simp

section
attribute [local program] reverse_eq_reverse_reverse_reverse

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

example := (by source_fun_prop : HasProgramInO reverseByCases _ _ _)

-- The source equation stays an ordinary mathematical goal.
example : HasProgramInO (List.reverse (α := Bool)) hole(⊢ program) (fun xs => ⌜xs⌝ₜ.size)
    (fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop via reverseByCases
  case source_eq => funext xs; cases xs <;> simp [reverseByCases]

example : HasProgramInO (userReverse (α := Bool)) hole(⊢ program) (fun xs => ⌜xs⌝ₜ.size)
    (fun xs => ⌜xs⌝ₜ.size) := by
  fill_hole program in source_fun_prop via List.reverse
  case source_eq => exact userReverse_eq

section
attribute [local program] userReverse_eq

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
  fill_hole program in source_fun_prop via (fun xs : List Bool => xs.reverse.reverse)
  case source_eq => funext xs; simp [retain]

-- The source equation does not optimize away the expressly selected program.
example : programRetainSlow = fun v => List.Code.reverse v >>= List.Code.reverse := rfl

section
@[local program] theorem retain_eq : retain = (fun xs : List Bool => xs.reverse.reverse) := by
  funext xs; simp [retain]

example := (by source_fun_prop : HasProgramInO retain programRetainSlow _ _)
end

example := (by source_fun_prop : HasProgramInO retain (fun v => pure v) _ _)

-- Source automation leaves unrelated proof goals alone.
example : HasProgramInO (userReverse (α := Bool)) hole(⊢ program) (fun xs => ⌜xs⌝ₜ.size)
    (fun xs => ⌜xs⌝ₜ.size) ∧ True := by
  constructor
  · fill_hole program in source_fun_prop via List.reverse
    case source_eq => exact userReverse_eq
  · trivial

namespace ReverseByCases

def userReverse {α : Type*} (xs : List α) := match xs with
  | [] => []
  | x :: xs => xs.reverse ++ [x]

theorem reverse_eq {α : Type*} : List.reverse (α := α) = userReverse := by
  funext xs
  cases xs <;> simp [userReverse]

-- Records that a function the library selects a program for gets a second one in a scope of its
-- own: a registration is not checked for duplicates, which is left to review. Where the scope is
-- open, a call uses the later registration, this one (checked below with `programCustomReverse`).
attribute [scoped program] reverse_eq

end ReverseByCases

-- The chosen interpretation states its own growth.
theorem hasProgramIn_customReverse {α : Type*} [UniqueEncoding Tree α] :
    HasProgramIn (List.reverse (α := α)) hole(⊢ program)
      IsO(fun xs => ⌜xs⌝ₜ.size) IsO(fun xs => ⌜xs⌝ₜ.size) := by
  abstract_hole program using programCustomReverse
  fill_hole program in source_fun_prop via ReverseByCases.userReverse
  case source_eq => exact ReverseByCases.reverse_eq

-- With the scoped registration of `ReverseByCases.reverse_eq` open, a call of `List.reverse` uses
-- its program, not the library's.
open scoped ReverseByCases in
example := (by source_fun_prop : HasProgramInO (List.reverse (α := Bool)) programCustomReverse _ _)

-- Records that of two registrations matching a call, the more specific one, reached through the
-- key `Bool` rather than a variable, is tried first whichever is registered later, as instance
-- search tries a more specific instance first: `reverse_eq_reverse_reverse_reverse`, stated on
-- `Bool` and registered first, is used rather than the general `ReverseByCases.reverse_eq`
-- registered after it. Its program reverses three times.
section
attribute [local program] reverse_eq_reverse_reverse_reverse
attribute [local program] ReverseByCases.reverse_eq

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
  fill_hole program in source_fun_prop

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

-- The program attribute saves the implementation of an equality's right-hand side for ordinary
-- nested calls.
@[program] theorem chosenReverse_eq {α : Type*} :
    chosenReverse (α := α) = ReverseByCases.userReverse := by
  rw [← ReverseByCases.reverse_eq]; rfl

example {α : Type*} [UniqueEncoding Tree α] := (by source_fun_prop : HasProgramInO
    (fun x : List α × Option (List α) =>
      match x.2 with | none => x.1 | some xs => chosenReverse xs) _ _ _)

attribute [program] userReverse_eq

namespace Scoped

def custom (xs : List Bool) := xs
@[scoped program] theorem custom_eq : custom = (fun xs : List Bool => xs.reverse.reverse) := by
  funext xs; simp [custom]

end Scoped

example := (by source_fun_prop : HasProgramInO Scoped.custom (fun v => pure v) _ _)

open scoped Scoped in
example := (by source_fun_prop : HasProgramInO Scoped.custom programRetainSlow _ _)

section
@[local program] theorem identity_eq :
    (id : List Bool → List Bool) = (fun xs => xs.reverse.reverse) := by funext xs; simp

example := (by source_fun_prop : HasProgramInO (id : List Bool → List Bool) programRetainSlow _ _)
end

-- An unsupported replacement does not fall back to the supported original source.
example : True := by
  fail_if_success
    have := (by source_fun_prop via (fun xs : List Nat => xs.map Nat.factorial) :
      HasProgramInO (List.reverse (α := Nat)) _ (fun xs => ⌜xs⌝ₜ.size) (fun xs => ⌜xs⌝ₜ.size))
  trivial

theorem conditionalChoice (h : False) : (id : List Bool → List Bool) = List.reverse :=
  False.elim h

/-- error: `program` needs an unconditional function equality; use a local `via` proof for a replacement depending on a hypothesis -/
#guard_msgs in
attribute [program] conditionalChoice

def unregisteredReverse : List Bool → List Bool
  | [] => []
  | x :: xs => unregisteredReverse xs ++ [x]

theorem unsupportedChoice : (List.reverse : List Bool → List Bool) = unregisteredReverse := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [unregisteredReverse, ← ih]

/-- error: source translation: `ComplexityTest.SourceTranslation.Guidance.unregisteredReverse` needs a registered implementation (choose replacement source with `via`, or register a function equality with `[program]`) -/
#guard_msgs in
attribute [program] unsupportedChoice

open Lean Elab Command in
run_elab do
  let env ← getEnv
  if env.constants.fold (init := false) (fun found name _ => found ||
      (`ComplexityTest.SourceTranslation.Guidance.unsupportedChoice.sourceProgram).isPrefixOf name) then
    throwError "a failed source registration left a partial implementation"

-- Guards the errors for a missing implementation: a class method without a selected one, here `+`
-- on indices, is not unfolded through its instance, also where it is the source function itself;
-- and a local function has no `HasProgramIn` hypothesis.
/-- error: source translation: `HAdd.hAdd` at `HAdd (Fin 3) (Fin 3) (Fin 3)` needs a selected implementation -/
#guard_msgs (substring := true) in
example := (by source_fun_prop : HasProgramInO (fun x : Fin 3 × Fin 3 => x.1 + x.2) _ _ _)

/-- error: source translation: `f` needs an implementation -/
#guard_msgs (substring := true) in
example (f : ℕ → ℕ) := (by source_fun_prop : HasProgramInO (fun n : ℕ => f n) _ _ _)

-- Records a limit (plan W88): a free variable used as a constant has no implementation, though its
-- program only writes its code (`HasProgramInO.const`); the translation asks for a local one. If
-- this starts to succeed, the local function `c : Unit → γ` in `TreeMachine.fp_option_elim` is no
-- longer needed.
/-- error: source translation: `b` needs an implementation (a `HasProgramIn` hypothesis) -/
#guard_msgs (substring := true) in
example {γ : Type*} [UniqueEncoding Tree γ] (b : γ) :=
  (by source_fun_prop : HasProgramInO (fun _ : Bool => b) _ _ _)

-- Records a limit (plan W89): `Option.elim` has no selected implementation, also when the function
-- applied to the value has a local one, so `TreeMachine.fp_option_elim` translates a `match` given
-- with `via`. If this starts to succeed, the `via` is no longer needed.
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
the source function itself; there the user gives the source with `via`. -/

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

-- The source `==` itself is given with `via` as the field of its instance.
theorem hasProgramIn_beq : HasProgramIn (fun x : Foo × Foo => x.1 == x.2) hole(⊢ program)
    IsO(fun x => ⌜x⌝ₜ.size) IsO(fun x => ⌜x⌝ₜ.size) := by
  abstract_hole program using programBeq
  fill_hole program in source_fun_prop via (fun x : Foo × Foo => x.1.a == x.2.a)
  case source_eq => rfl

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

end ComplexityTest.SourceTranslation.Guidance
