/-
Copyright (c) 2026 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public meta import Lean.LabelAttribute
public import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Simp.Attr
public import Complexity.Tactic.Dominated.Attr

public meta section

namespace Complexity.TreeProgram.Source

/-- Explicit source choices take precedence over default lambda implementations.
Mathlib's lambda-rule registry does not retain theorem priorities. -/
initialize sourceSavedImplementationExt : Lean.LabelExtension ← Lean.mkLabelExt

/-- Selected implementations indexed by the pattern of their source, in which the paths of the
input are variables (`Search.sourcePattern?`), and the names so indexed. A call finds its
candidates here as an instance is found: instances are not part of the keys, which are reduced at
reducible transparency. -/
initialize sourcePatternExt : Lean.SimpleScopedEnvExtension
    (Array Lean.Meta.DiscrTree.Key × Lean.Name) (Lean.Meta.DiscrTree Lean.Name × Lean.NameSet) ←
  Lean.registerSimpleScopedEnvExtension {
    initial := ({}, {})
    addEntry := fun s e => (s.1.insertKeyValue e.1 e.2, s.2.insert e.2)
  }

/-- Views `⌜x⌝ₜ = ⌜w⌝ₜ` equating a value's tree code with another value's (such as `Fin`, subtypes,
vectors, or zero-cost rewrites), field equations `g (f a) = v`, and constant-path subtree
equations `⌜e⌝ₜ = ⌜b⌝ₜ.subtree path`. The source translation computes or extracts values through
these equations without changing their codes. -/
register_simp_attr source_view

end Complexity.TreeProgram.Source
