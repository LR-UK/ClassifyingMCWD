module
public import MCWDClassification.CoordinateBandInterior
public import MCWDClassification.CompactRegularLeafCover

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- The frontier of a closed coordinate band consists exactly of its two
endpoint levels. -/
theorem coordinate_band_frontier_eq_endpoint_levels
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u) (A W : Set X)
    (hA : IsClosed A) (hW : IsOpen W) (a b : ℝ) (hab : a < b)
    (hband : A = W ∩ u ⁻¹' Icc a b) :
    frontier A = A ∩ {x | u x = a ∨ u x = b} := by
  have hi := (coordinate_band_interior_and_closure u hu ho A W hA hW hab hband).1
  ext x
  rw [frontier, hA.closure_eq, hi]
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hxband := hband ▸ hx.1
    by_cases ha : u x = a
    · exact Or.inl ha
    by_cases hb : u x = b
    · exact Or.inr hb
    exfalso
    exact hx.2 ⟨hxband.1, lt_of_le_of_ne hxband.2.1 (Ne.symm ha),
      lt_of_le_of_ne hxband.2.2 hb⟩
  · rintro ⟨hx, ha | hb⟩
    · refine ⟨hx, ?_⟩
      intro hi
      exact (ne_of_gt hi.2.1) ha
    · refine ⟨hx, ?_⟩
      intro hi
      exact (ne_of_lt hi.2.2) hb

/-- Whole-leaf saturation of a band passes to its endpoint frontier. -/
theorem levelComponent_subset_band_frontier
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (A : Set X) (a b : ℝ)
    (hfront : frontier A = A ∩ {x | u x = a ∨ u x = b})
    (hsat : ∀ x ∈ A, levelComponent u x ⊆ A)
    (x : X) (hx : x ∈ frontier A) : levelComponent u x ⊆ frontier A := by
  have hx' := hfront ▸ hx
  intro y hy
  rw [hfront]
  refine ⟨hsat x hx'.1 hy, ?_⟩
  have hlevel := levelComponent_subset u x hy
  change u y = a ∨ u y = b
  rw [hlevel]
  exact hx'.2

/-- A compact regular coordinate band made of whole leaves has a frontier
which is exactly a finite union of whole connected level leaves. -/
theorem finite_whole_leaf_band_frontier
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    (u : M → ℝ) (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set M) (hA : IsCompact A) (hW : IsOpen W)
    (a b : ℝ) (hab : a < b) (hband : A = W ∩ u ⁻¹' Icc a b)
    (hsat : ∀ x ∈ A, levelComponent u x ⊆ A)
    (hh : ∀ x ∈ frontier A, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ frontier A,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ (s : Finset ↥(frontier A ∩ {x | u x = a}))
      (t : Finset ↥(frontier A ∩ {x | u x = b})),
      frontier A = (⋃ x ∈ s, levelComponent u x.val) ∪
        (⋃ x ∈ t, levelComponent u x.val) := by
  have hfront := coordinate_band_frontier_eq_endpoint_levels u hu ho A W hA.isClosed hW a b hab hband
  have hlevels : ∀ x ∈ frontier A, u x = a ∨ u x = b := fun x hx => (hfront ▸ hx).2
  obtain ⟨s, t, hcover⟩ := finite_two_regular_level_leaf_cover u hu (frontier A)
    (hA.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hA.isClosed.closure_subset)) a b hlevels hh hr
  refine ⟨s, t, subset_antisymm hcover ?_⟩
  intro y hy
  rcases hy with hy | hy
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    obtain ⟨_, hy⟩ := mem_iUnion.mp hx
    exact levelComponent_subset_band_frontier u A a b hfront hsat x.val x.property.1 hy
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    obtain ⟨_, hy⟩ := mem_iUnion.mp hx
    exact levelComponent_subset_band_frontier u A a b hfront hsat x.val x.property.1 hy

end MCWDClassification
