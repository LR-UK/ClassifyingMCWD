module
public import MCWDClassification.ProperSurfacePreimageBorderedCore
public import MCWDClassification.SurfaceHalfPlaneBoundaryComponents
public import MCWDClassification.ComponentHalfPlaneClosureGerm

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Extend the existing planar half-plane component argument to a
general ambient space, retaining equality of the actual open-component
germs. The connected half-ball and an actual point of the approaching
component construct the agreement. -/
theorem component_germ_of_local_right_halfplane
    {X : Type*} [TopologicalSpace X]
    {F : Set X} (a : X) (e : OpenPartialHomeomorph X ℂ) {p : X}
    (hp : p ∈ e.source)
    (hside : ∀ w ∈ e.source, w ∈ F ↔ 0 < (e w).re)
    (hpC : p ∈ closure (connectedComponentIn F a)) :
    ∀ᶠ w in 𝓝 p, w ∈ connectedComponentIn F a ↔ w ∈ F := by
  let C := connectedComponentIn F a
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let H := ball (e p) r ∩ {w : ℂ | 0 < w.re}
  let V := e.source ∩ e ⁻¹' ball (e p) r
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hpV : p ∈ V := ⟨hp,mem_ball_self hr⟩
  have hHT : H ⊆ e.target := fun w hw => hrT hw.1
  have hL : IsPreconnected (e.symm '' H) :=
    (((convex_ball (e p) r).inter (convex_halfSpace_re_gt 0)).isPreconnected).image
      e.symm (e.symm.continuousOn.mono hHT)
  have heq : e.symm '' H = V ∩ F := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hvT := hHT hv
      refine ⟨⟨e.map_target hvT,?_⟩,?_⟩
      · change e (e.symm v) ∈ ball (e p) r
        rw [e.right_inv hvT]; exact hv.1
      · apply (hside _ (e.map_target hvT)).mpr
        rw [e.right_inv hvT]; exact hv.2
    · rintro ⟨hwV,hwF⟩
      exact ⟨e w,⟨hwV.2,(hside w hwV.1).mp hwF⟩,e.left_inv hwV.1⟩
  obtain ⟨x,hxV,hxC⟩ := mem_closure_iff_nhds.mp hpC V (hV.mem_nhds hpV)
  have hxL : x ∈ e.symm '' H := heq.symm ▸ ⟨hxV,connectedComponentIn_subset F a hxC⟩
  have hLC : e.symm '' H ⊆ C := by
    have hLF : e.symm '' H ⊆ F := heq ▸ inter_subset_right
    have hinto := hL.subset_connectedComponentIn hxL hLF
    change e.symm '' H ⊆ connectedComponentIn F a
    rw [connectedComponentIn_eq hxC]
    exact hinto
  filter_upwards [hV.mem_nhds hpV] with w hwV
  refine ⟨fun hw => connectedComponentIn_subset F a hw, ?_⟩
  intro hwF
  exact hLC (heq.symm ▸ ⟨hwV, hwF⟩)

/-- The actual boundary coordinates of an open set give boundary
coordinates on each approaching connected component. No component
extension or boundary-agreement hypothesis is supplied. -/
theorem component_boundary_halfplane_coordinates
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (F : Set X) (hF : IsOpen F) (a : X) (ha : a ∈ F)
    (hboundary : ∀ p ∈ frontier F,
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ w ∈ e.source, w ∈ F ↔ 0 < (e w).re) :
    ∀ p ∈ frontier (connectedComponentIn F a),
      ∃ e : OpenPartialHomeomorph X ℂ, p ∈ e.source ∧
        ∀ w ∈ e.source, w ∈ connectedComponentIn F a ↔ 0 < (e w).re := by
  intro p hp
  have hpf : p ∈ frontier F := by
    refine ⟨closure_mono (connectedComponentIn_subset F a) hp.1, ?_⟩
    rw [hF.interior_eq]
    exact frontier_open_component_subset_compl hF ha hp
  obtain ⟨e, hpe, he⟩ := hboundary p hpf
  have hG := component_germ_of_local_right_halfplane a e hpe he hp.1
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.mem_nhds_iff.mp hG
  let q := e.restrOpen V hVo
  exact ⟨q, ⟨hpe, hpV⟩, fun w hw => (hV hw.2).trans (he w hw.1)⟩

/-- Each actual preimage component has compact connected bordered
closure and maps onto the target core. This supplies the connected
surface needed for the author's finite-subsurface genus calculation. -/
theorem proper_preimage_component_compact_bordered_properties
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ y ∈ frontier Ω,
      ∃ q : OpenPartialHomeomorph N ℂ, y ∈ q.source ∧
        ∀ z ∈ q.source, z ∈ Ω ↔ 0 < (q z).re)
    (hreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : M) (ha : a ∈ f ⁻¹' Ω) :
    let C := connectedComponentIn (f ⁻¹' Ω) a
    IsOpen C ∧ IsConnected C ∧ IsCompact (closure C) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure C)) ∧
      Finite (ConnectedComponents (frontier C)) ∧
      f '' C = Ω ∧ MapsTo f (frontier C) (frontier Ω) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let C := connectedComponentIn (f ⁻¹' Ω) a
  obtain ⟨hCo, hCc, hCcompact, hCmaps⟩ :=
    proper_preimage_component_closure_properties f hp Ω hΩ hcompact ha
  have hpreboundary := surface_preimage_boundary_halfplane_coordinates f hf ho Ω hboundary hreg
  have hCb := component_boundary_halfplane_coordinates (f ⁻¹' Ω)
    (hΩ.preimage hf.continuous) a ha hpreboundary
  exact ⟨hCo, hCc, hCcompact,
    exists_chartedSpace_closure_of_boundary_halfplane_coordinates C hCo hCb,
    finite_frontier_components_of_compact_closure_halfplane_coordinates C hCcompact hCb,
    proper_open_preimage_component_image f hp ho Ω hΩ hΩconn hcompact ha, hCmaps⟩

#print axioms component_germ_of_local_right_halfplane
#print axioms component_boundary_halfplane_coordinates
#print axioms proper_preimage_component_compact_bordered_properties
end MCWDClassification
