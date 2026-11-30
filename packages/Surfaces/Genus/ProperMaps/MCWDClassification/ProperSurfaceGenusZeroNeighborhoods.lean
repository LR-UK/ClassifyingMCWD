module
/- Assembly of the already checked regular finite-chart cover and
finite target-core genus-zero endpoint for the author's exhaustion route. -/
public import MCWDClassification.ProperSurfaceOpenCoreGenusZero
public import MCWDClassification.ProperSurfaceFiniteBorderedCorePair
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Filter Metric
open scoped Topology Manifold
namespace MCWDClassification

/-- Each compact connected target set containing an image basepoint
lies in a relatively compact genus-zero regular target neighbourhood.
This constructs the neighbourhood; its genus is not assumed. -/
theorem exists_genusZero_regular_neighborhood_of_proper_genusZero_source
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [PreconnectedSpace M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (hgenus : SurfaceGenusZero M)
    (K W : Set N) (hK : IsCompact K) (hc : IsConnected K)
    (hW : IsOpen W) (hKW : K ⊆ W) (x0 : M) (hx0 : f x0 ∈ K) :
    ∃ Ω : Set N, IsOpen Ω ∧ IsConnected Ω ∧ K ⊆ Ω ∧
      IsCompact (closure Ω) ∧ closure Ω ⊆ W ∧ SurfaceGenusZero Ω := by
  obtain ⟨R, s, S, hR, hΩo, hΩc, hKΩ, hcompact, hclW, hunramified⟩ :=
    exists_connected_regular_finite_chart_cover f hf ho hp K W hK hc hW hKW
  let Ω := ⋃ y ∈ s, (chartAt ℂ y.val).symm ''
    ball (chartAt ℂ y.val y.val) (S.radius y)
  have hb : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re :=
    selected_chart_disc_union_boundary_halfplane_coordinates S
      (fun y hy => (half_pos (hR y hy).1).le) (fun y hy => (hR y hy).2.1)
  have hΩg : SurfaceGenusZero Ω :=
    surfaceGenusZero_open_core_of_proper_genusZero_source f hf ho hp hgenus
      Ω hΩo hΩc hcompact hb hunramified x0 (hKΩ hx0)
  exact ⟨Ω, hΩo, hΩc, hKΩ, hcompact, hclW, hΩg⟩

end MCWDClassification
#print axioms MCWDClassification.exists_genusZero_regular_neighborhood_of_proper_genusZero_source
