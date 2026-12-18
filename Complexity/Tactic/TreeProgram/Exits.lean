/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Complexity.Tactic.TreeProgram.Implementation
public import Complexity.Tactic.Dominated.Basic
public import Complexity.Resources.TreeMachine.Program
public import Complexity.Classes.Functions.Basic
public import Complexity.Classes.TreeFunctions.UnitTime
public import Complexity.Encoding.TreeSize

/-! # Exits from implementations to the tree machine

The theorems that turn an implementation into a time-space bound on the tree machine and into
membership in its function classes, for the internal specification `Implements`, the form the
translation composes (`Internal.HasProgramInO`) and `HasProgramIn`. `model_fun_prop` (in
`Translation`) reduces its goals by them.
-/

@[expose] public section

open Complexity TreeProgram

namespace Complexity.TreeProgram.Source

open Internal (HasProgramInO)

/-- Compile a fixed source program with budgets indexed by its actual input. -/
theorem Implements.computableWithin {α β : Type*}
    [UniqueEncoding Tree α] [UniqueEncoding Tree β]
    {p : Value → Code Value} {f : α → β} {b : Bounds α} {time space : α → ℕ}
    (hp : Implements p f b)
    (hb : ∀ x, b.time x + 4 ≤ time x ∧ max ⌜x⌝ₜ.size (b.peak x) + 2 ≤ space x) :
    TimeSpaceModel.tree.ComputableWithin f time
      (fun x => (p .input).registers * space x) := by
  refine ⟨_, ⟨(p .input).registers, inferInstance, _, inferInstance,
    (p .input).compile, rfl⟩, ?_⟩
  apply Encoding.Computes.iff_of_uniqueEncoding.mpr
  intro x
  have hr := (hp.2 .input 1 (Function.update (fun _ => Tree.nil) 0 ⌜x⌝ₜ) x
    le_rfl (by simp)).mono le_rfl (Nat.le_max_right ⌜x⌝ₜ.size _) (fun _ _ h => h.1)
  exact (hr.compile (Nat.le_max_left _ _)).mono (hb x).1
    (Nat.mul_le_mul_left _ (hb x).2)

namespace Internal.HasProgramInO

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β] {f : α → β}
  {program : Value → Code Value} {t p : α → ℕ}

/-- Keep loading, controller and peak costs when hiding the fixed machine's register factor. -/
theorem computableIn (hf : HasProgramInO f program t p) :
    TimeSpaceModel.tree.ComputableIn f IsO(fun x => t x + 4)
      IsO(fun x => max ⌜x⌝ₜ.size (p x) + 2) := by
  obtain ⟨b, h, ht, hp⟩ := hf.sound
  exact ⟨fun x => b.time x + 4,
    fun x => (program .input).registers * (max ⌜x⌝ₜ.size (b.peak x) + 2),
    h.computableWithin (fun _ => ⟨le_rfl, le_rfl⟩), ht.add (Dominated.refl _),
    (((Dominated.refl _).max hp).add (Dominated.refl _)).const_mul_left _⟩

/-- Compare the input budgets at the machine boundary. Loading and storage overheads remain
explicit. -/
theorem computableIn_of_dominated {T S : α → ℕ} (hf : HasProgramInO f program t p)
    (ht : Dominated (fun x => t x + 4) T)
    (hp : Dominated (fun x => max ⌜x⌝ₜ.size (p x) + 2) S) :
    TimeSpaceModel.tree.ComputableIn f IsO(T) IsO(S) :=
  hf.computableIn.mono (fun _ h => h.trans ht) (fun _ h => h.trans hp)

end Internal.HasProgramInO

end Complexity.TreeProgram.Source

namespace Complexity

namespace TreeProgram.Source.Internal.HasProgramInO

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β]
  {f : α → β} {program : Value → Code Value} {t p : α → ℕ} {T S : ℕ → ℕ}

theorem mem_fdtisp (hf : HasProgramInO f program (fun x => T ⌜x⌝ₜ.size) (fun x => S ⌜x⌝ₜ.size))
    (input : Dominated (fun x : α => ⌜x⌝ₜ.size) (fun x => S ⌜x⌝ₜ.size))
    (time_overhead : Dominated (fun _ : α => 4) (fun x => T ⌜x⌝ₜ.size))
    (space_overhead : Dominated (fun _ : α => 2) (fun x => S ⌜x⌝ₜ.size)) :
    f ∈ FDTISP .tree T S :=
  (hf.computableIn_of_dominated
    ((Dominated.refl _).add_same time_overhead)
    ((input.max_same (Dominated.refl _)).add_same space_overhead)).mem_fdtisp

/-- Compare the structural growth with the scale functions at the model boundary. -/
theorem mem_fdtisp_of_dominated (hf : HasProgramInO f program t p)
    (ht : Dominated (fun x => t x + 4) (fun x => T ⌜x⌝ₜ.size))
    (hp : Dominated (fun x => max ⌜x⌝ₜ.size (p x) + 2) (fun x => S ⌜x⌝ₜ.size)) :
    f ∈ FDTISP .tree T S :=
  (hf.computableIn_of_dominated ht hp).mem_fdtisp

/-- Exact-size envelopes are used only where an eventual scale comparison is required.
This permits finite input types to inhabit a zero eventual class without weakening their
all-input program or machine specifications. -/
theorem mem_fdtisp_of_sizeEnvelope (hf : HasProgramInO f program t p)
    (ht : DominatedAtTop (sizeEnvelope (fun x => t x + 4)) T)
    (hp : DominatedAtTop (sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2)) S) :
    f ∈ FDTISP .tree T S := by
  have hm := hf.computableIn.mono
    (fun _ h => h.trans (Dominated.of_le (le_sizeEnvelope (fun x => t x + 4))))
    (fun _ h => h.trans (Dominated.of_le (le_sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2))))
  exact FDTISP.mono ht hp hm.mem_fdtisp

/-- The usual positive powers of encoding size absorb the model's input storage,
fixed controller overheads and fixed register factor. -/
theorem mem_fdtisp_pow {t s : ℕ}
    (hf : HasProgramInO f program (fun x => ⌜x⌝ₜ.size ^ t) (fun x => ⌜x⌝ₜ.size ^ s))
    (hs : 0 < s) : f ∈ FDTISP .tree (fun n => n ^ t) (fun n => n ^ s) := by
  apply hf.mem_fdtisp
  · exact Dominated.of_le fun x => Nat.le_self_pow (by omega) _
  · exact Dominated.const_of_pos 4 (fun x => Nat.pow_pos (Tree.size_pos ⌜x⌝ₜ))
  · exact Dominated.const_of_pos 2 (fun x => Nat.pow_pos (Tree.size_pos ⌜x⌝ₜ))

/-- A time growth polynomial in the input code size gives polynomial time, with no degree
written. -/
theorem mem_fp (hf : HasProgramInO f program t p) (ht : IsPoly (fun x => ⌜x⌝ₜ.size) t) :
    f ∈ FP .tree := by
  obtain ⟨d, ht⟩ := ht
  have h := hf.mem_fdtisp_of_dominated (T := fun n => (n + 1) ^ d)
    (S := sizeEnvelope fun x => max ⌜x⌝ₜ.size (p x) + 2)
    (ht.add_same (Dominated.const_of_pos 4 fun _ => Nat.pow_pos (Nat.succ_pos _)))
    (Dominated.of_le (le_sizeEnvelope _))
  exact FP.of_isPoly (FDTISP.subset_time h) ⟨d, .refl _⟩

/-- Time and peak growths polynomial in the input code size give polynomial time in the size-cost
model, which charges each step by the size of its trees, with no degree written. -/
theorem mem_fp_sizeCost (hf : HasProgramInO f program t p) (ht : IsPoly (fun x => ⌜x⌝ₜ.size) t)
    (hp : IsPoly (fun x => ⌜x⌝ₜ.size) p) : f ∈ FP .sizeCostTree := by
  obtain ⟨d, ht⟩ := ht
  obtain ⟨e, hp⟩ := hp
  have hpos (x : α) : 0 < ⌜x⌝ₜ.size + 1 := Nat.succ_pos _
  have hs : Dominated (fun x : α => ⌜x⌝ₜ.size) fun x => (⌜x⌝ₜ.size + 1) ^ (e + 1) :=
    Dominated.of_le fun x => (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero e) _)
  have h := hf.mem_fdtisp_of_dominated (T := fun n => (n + 1) ^ d)
    (S := fun n => (n + 1) ^ (e + 1))
    (ht.add_same (Dominated.const_of_pos 4 fun _ => Nat.pow_pos (Nat.succ_pos _)))
    ((hs.max_same (hp.mono_pow (Nat.le_succ e) hpos)).add_same
      (Dominated.const_of_pos 2 fun _ => Nat.pow_pos (Nat.succ_pos _)))
  exact FP.of_isPoly
    (FDTISP.subset_time (TreeMachine.fdtisp_unitTime_subset_sizeCost _ _ h)) (by dominated)

end TreeProgram.Source.Internal.HasProgramInO

/-- A program with time polynomial in a measure polynomial in the input code size gives
polynomial time. The condition on the measure is closed by `dominated` unless given. -/
theorem TreeProgram.Source.HasProgramIn.mem_fp {α β : Type*} [UniqueEncoding Tree α]
    [UniqueEncoding Tree β] {f : α → β} {program : Value → Code Value} {s : α → ℕ}
    {P : (α → ℕ) → Prop} (h : HasProgramIn f program (IsPoly s) P)
    (hs : IsPoly (fun x => ⌜x⌝ₜ.size) s := by dominated) : f ∈ FP .tree :=
  h.hasProgramInO.mem_fp (IsPoly.comp (h := id) h.time_spec hs)

/-- A program with time and peak polynomial in measures polynomial in the input code size gives
polynomial time in the size-cost model. The conditions on the measures are closed by `dominated`
unless given. -/
theorem TreeProgram.Source.HasProgramIn.mem_fp_sizeCost {α β : Type*} [UniqueEncoding Tree α]
    [UniqueEncoding Tree β] {f : α → β} {program : Value → Code Value} {s s' : α → ℕ}
    (h : HasProgramIn f program (IsPoly s) (IsPoly s'))
    (hs : IsPoly (fun x => ⌜x⌝ₜ.size) s := by dominated)
    (hs' : IsPoly (fun x => ⌜x⌝ₜ.size) s' := by dominated) : f ∈ FP .sizeCostTree :=
  h.hasProgramInO.mem_fp_sizeCost (IsPoly.comp (h := id) h.time_spec hs)
    (IsPoly.comp (h := id) h.peak_spec hs')

/-! The exits of an implementation within `O(t)` and `O(p)` are those of the form the translation
composes, with the same growths. -/

namespace TreeProgram.Source.HasProgramIn

open Internal (HasProgramInO)

variable {α β : Type*} [UniqueEncoding Tree α] [UniqueEncoding Tree β]
  {f : α → β} {program : Value → Code Value} {t p : α → ℕ} {T S : ℕ → ℕ}

theorem computableIn (h : HasProgramIn f program IsO(t) IsO(p)) :
    TimeSpaceModel.tree.ComputableIn f IsO(fun x => t x + 4)
      IsO(fun x => max ⌜x⌝ₜ.size (p x) + 2) :=
  h.toHasProgramInO.computableIn

theorem mem_fdtisp_of_sizeEnvelope (h : HasProgramIn f program IsO(t) IsO(p))
    (ht : DominatedAtTop (sizeEnvelope (fun x => t x + 4)) T)
    (hp : DominatedAtTop (sizeEnvelope (fun x => max ⌜x⌝ₜ.size (p x) + 2)) S) :
    f ∈ FDTISP .tree T S :=
  h.toHasProgramInO.mem_fdtisp_of_sizeEnvelope ht hp

theorem mem_fdtisp_pow {t s : ℕ}
    (h : HasProgramIn f program IsO(fun x => ⌜x⌝ₜ.size ^ t) IsO(fun x => ⌜x⌝ₜ.size ^ s))
    (hs : 0 < s) : f ∈ FDTISP .tree (fun n => n ^ t) (fun n => n ^ s) :=
  h.toHasProgramInO.mem_fdtisp_pow hs

end TreeProgram.Source.HasProgramIn

end Complexity

end
