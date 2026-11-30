module
public import MCWDClassification.ProperSurfacePreimageBorderedCore
public import MCWDClassification.SurfaceHalfPlaneBoundaryComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual target core and its full proper preimage both have
compact bordered closures and finitely many geometric boundary
components. This constructs the finite-subsurface setting required
before capping and applying the bordered genus calculation. -/
theorem exists_compact_bordered_surface_core_and_full_preimage
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K W : Set N) (hK : IsCompact K) (hc : IsConnected K)
    (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ Ω : Set N, IsOpen Ω ∧ IsConnected Ω ∧ K ⊆ Ω ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ W ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure Ω)) ∧
      closure (f ⁻¹' Ω) = f ⁻¹' closure Ω ∧
      IsCompact (closure (f ⁻¹' Ω)) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure (f ⁻¹' Ω))) ∧
      Finite (ConnectedComponents (frontier Ω)) ∧
      Finite (ConnectedComponents (frontier (f ⁻¹' Ω))) ∧
      ∀ x, f x ∈ frontier Ω →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨R, s, S, hR, hΩo, hΩc, hKΩ, hcompact, hclW, hunramified⟩ :=
    exists_connected_regular_finite_chart_cover f hf ho hp K W hK hc hW hKW
  let Ω := ⋃ y ∈ s, (chartAt ℂ y.val).symm ''
    ball (chartAt ℂ y.val y.val) (S.radius y)
  have hb : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re :=
    selected_chart_disc_union_boundary_halfplane_coordinates S
      (fun y hy => (half_pos (hR y hy).1).le) (fun y hy => (hR y hy).2.1)
  have hatlas : Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure Ω)) :=
    exists_chartedSpace_closure_of_boundary_halfplane_coordinates Ω hΩo hb
  obtain ⟨heq, hprecompact, hprechart⟩ :=
    surface_preimage_compact_bordered_closure f hf ho hp Ω hΩo hcompact hb hunramified
  have hbp := surface_preimage_boundary_halfplane_coordinates f hf ho Ω hb hunramified
  exact ⟨Ω, hΩo, hΩc, hKΩ, hcompact, hclW, hatlas, heq, hprecompact, hprechart,
    finite_frontier_components_of_compact_closure_halfplane_coordinates Ω hcompact hb,
    finite_frontier_components_of_compact_closure_halfplane_coordinates
      (f ⁻¹' Ω) hprecompact hbp, hunramified⟩

#print axioms exists_compact_bordered_surface_core_and_full_preimage
end MCWDClassification
