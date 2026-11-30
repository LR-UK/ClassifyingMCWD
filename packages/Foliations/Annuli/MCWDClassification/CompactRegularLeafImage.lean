module
public import MCWDClassification.ThinSystemBandLeafCoverings
public import Mathlib.Topology.Connected.Clopen

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- A compact regular leaf maps onto the entire connected target leaf.
Compactness makes the open leaf image closed as well. -/
theorem image_compact_regular_levelComponent
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (u : M → ℝ) (v : N → ℝ) (hrec : ∀ x, u x = v (f x)) (a : M)
    (hc : IsCompact (levelComponent u a))
    (hv : ∀ x ∈ levelComponent u a, RiemannDynamics.MHarmonicAt v (f x))
    (hu : ∀ x ∈ levelComponent u a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    f '' levelComponent u a = levelComponent v (f a) := by
  let g := levelLeafMap f u v hf.continuous hrec a
  let : CompactSpace (levelComponent u a) := isCompact_iff_compactSpace.mp hc
  let : ConnectedSpace (levelComponent v (f a)) :=
    isConnected_iff_connectedSpace.mp (isConnected_levelComponent v (f a))
  have hg : IsLocalHomeomorph g :=
    isLocalHomeomorph_surface_regular_levelLeafMap f hf u v hrec a hv hu
  have hclosed : IsClosed (range g) := (isCompact_range hg.continuous).isClosed
  have hopen : IsOpen (range g) := hg.isOpenMap.isOpen_range
  have hrange : range g = univ := (show IsClopen (range g) from ⟨hclosed, hopen⟩).eq_univ
    ⟨g ⟨a, mem_levelComponent u a⟩, ⟨⟨a, mem_levelComponent u a⟩, rfl⟩⟩
  apply Subset.antisymm (mapsTo_levelComponent u v f hf.continuous hrec a).image_subset
  intro y hy
  have hy' : (⟨y, hy⟩ : levelComponent v (f a)) ∈ range g := hrange ▸ mem_univ _
  obtain ⟨x, hx⟩ := hy'
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

end MCWDClassification
