module
public import MCWDClassification.ProperSurfaceCompactBorderedCore
public import MCWDClassification.ProperSurfaceRegularCoreCovering

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual boundary half-plane coordinates pull back through the
local inverses of the holomorphic map. Branches in the interior cause
no difficulty; regularity is required only above the actual boundary. -/
theorem surface_preimage_boundary_halfplane_coordinates
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (ho : IsOpenMap f)
    (Ω : Set N)
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    ∀ x ∈ frontier (f ⁻¹' Ω),
      ∃ q : OpenPartialHomeomorph M ℂ, x ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ f ⁻¹' Ω ↔ 0 < (q z).re := by
  intro x hx
  have hfx : f x ∈ frontier Ω := by
    change x ∈ f ⁻¹' frontier Ω
    rw [ho.preimage_frontier_eq_frontier_preimage hf.continuous]
    exact hx
  obtain ⟨q, hfxq, hq⟩ := hboundary (f x) hfx
  obtain ⟨e, hxe, hef⟩ :=
    surface_local_homeomorph_of_chart_deriv_ne_zero f hf x (hreg x hfx)
  let d := e.trans q
  refine ⟨d, ⟨hxe, by change e x ∈ q.source; simpa only [hef] using hfxq⟩, ?_⟩
  intro z hz
  change f z ∈ Ω ↔ 0 < (q (e z)).re
  rw [hef]
  exact hq (f z) (by rw [← hef]; exact hz.2)

/-- A proper open holomorphic map has compact bordered full preimage
above a compactly contained domain with the constructed regular
boundary. The closure equality is proved from continuity and openness;
it does not treat a point-punctured surface as compact. -/
theorem surface_preimage_compact_bordered_closure
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    closure (f ⁻¹' Ω) = f ⁻¹' closure Ω ∧
      IsCompact (closure (f ⁻¹' Ω)) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure (f ⁻¹' Ω))) := by
  have heq : closure (f ⁻¹' Ω) = f ⁻¹' closure Ω :=
    (ho.preimage_closure_eq_closure_preimage hf.continuous Ω).symm
  refine ⟨heq, heq.symm ▸ hp.isCompact_preimage hc, ?_⟩
  exact exists_chartedSpace_closure_of_boundary_halfplane_coordinates
    (f ⁻¹' Ω) (hΩ.preimage hf.continuous)
    (surface_preimage_boundary_halfplane_coordinates f hf ho Ω hboundary hreg)

#print axioms surface_preimage_boundary_halfplane_coordinates
#print axioms surface_preimage_compact_bordered_closure
end MCWDClassification
