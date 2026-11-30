module
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section
open Set Filter
open scoped Topology
namespace MCWDClassification

/-- The two convergence clauses in Definition 2.7, source lines 469–476.
Closedness and local compact metrisability belong to the ambient hypotheses
when applying this predicate. No compactness theorem is assumed here. -/
def GeometricallyConverges {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (D : Set X) : Prop :=
  (∀ (k : ℕ → ℕ), StrictMono k → ∀ (x : ℕ → X) (a : X),
    (∀ n, x n ∈ C (k n)) → Tendsto x atTop (𝓝 a) → a ∈ D) ∧
  (∀ a ∈ D, ∃ x : ℕ → X, (∀ n, x n ∈ C n) ∧ Tendsto x atTop (𝓝 a))

/-- Strict auxiliary distance clause for a leaf. This has no common-cutoff
exception and is not the revised Definition 1.7; the latter is encoded by
HyperbolicSystem.IsEventuallyIsometricFoliation. -/
def EventuallyIsometricOnLeaf {X : Type*}
    (distance : ℕ → X → X → ℝ) (leaf : Set X) : Prop :=
  ∀ z ∈ leaf, ∀ w ∈ leaf, z ≠ w →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, distance n z w = c

end MCWDClassification
