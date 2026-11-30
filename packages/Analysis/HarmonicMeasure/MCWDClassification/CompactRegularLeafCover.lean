module
public import MCWDClassification.SurfaceRegularLeafMap

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Compact subsets of a fixed regular level meet only finitely many connected
level leaves, by the connected slices supplied by regular harmonic charts. -/
theorem finite_regular_level_leaf_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (K : Set M) (hK : IsCompact K)
    (c : ℝ) (hc : ∀ x ∈ K, u x = c)
    (hh : ∀ x ∈ K, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ K, fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ s : Finset K, K ⊆ ⋃ a ∈ s, levelComponent u a.val := by
  classical
  have hlocal (a : K) : ∃ V : Set M, IsOpen V ∧ a.val ∈ V ∧
      V ⊆ univ ∧ IsPreconnected ({y | u y = u a.val} ∩ V) :=
    exists_surface_regular_connected_slice u a.val (hh a.val a.property)
      (hr a.val a.property) univ isOpen_univ (mem_univ a.val)
  choose V hVo haV _ hVc using hlocal
  have hcover : K ⊆ ⋃ a : K, V a := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, haV ⟨a, ha⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hcover
  refine ⟨s, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨has, hxV⟩ := mem_iUnion.mp ha
  have hsub : {y | u y = u a.val} ∩ V a ⊆ levelComponent u a.val :=
    (hVc a).subset_connectedComponentIn ⟨rfl, haV a⟩ inter_subset_left
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨has, hsub ⟨(hc x hx).trans (hc a.val a.property).symm, hxV⟩⟩⟩

/-- A compact saturated subset of one regular level is a finite union of
whole connected level leaves. -/
theorem finite_regular_level_leaf_union
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (K : Set M) (hK : IsCompact K)
    (c : ℝ) (hc : ∀ x ∈ K, u x = c)
    (hh : ∀ x ∈ K, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ K, fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (hsat : ∀ x ∈ K, levelComponent u x ⊆ K) :
    ∃ s : Finset K, K = ⋃ a ∈ s, levelComponent u a.val := by
  obtain ⟨s, hs⟩ := finite_regular_level_leaf_cover u K hK c hc hh hr
  refine ⟨s, subset_antisymm hs ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨_, hxleaf⟩ := mem_iUnion.mp ha
  exact hsat a.val a.property hxleaf

/-- The two-level version used for compact boundaries of harmonic bands. -/
theorem finite_two_regular_level_leaf_cover
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (hu : Continuous u) (K : Set M) (hK : IsCompact K)
    (c d : ℝ) (hlevels : ∀ x ∈ K, u x = c ∨ u x = d)
    (hh : ∀ x ∈ K, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ K, fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ (s : Finset ↥(K ∩ {x | u x = c})) (t : Finset ↥(K ∩ {x | u x = d})),
      K ⊆ (⋃ a ∈ s, levelComponent u a.val) ∪ (⋃ a ∈ t, levelComponent u a.val) := by
  obtain ⟨s, hs⟩ := finite_regular_level_leaf_cover u (K ∩ {x | u x = c})
    (hK.inter_right (isClosed_eq hu continuous_const)) c (fun _ hx => hx.2)
    (fun x hx => hh x hx.1) (fun x hx => hr x hx.1)
  obtain ⟨t, ht⟩ := finite_regular_level_leaf_cover u (K ∩ {x | u x = d})
    (hK.inter_right (isClosed_eq hu continuous_const)) d (fun _ hx => hx.2)
    (fun x hx => hh x hx.1) (fun x hx => hr x hx.1)
  refine ⟨s, t, ?_⟩
  intro x hx
  rcases hlevels x hx with hc | hd
  · exact Or.inl (hs ⟨hx, hc⟩)
  · exact Or.inr (ht ⟨hx, hd⟩)

end MCWDClassification
