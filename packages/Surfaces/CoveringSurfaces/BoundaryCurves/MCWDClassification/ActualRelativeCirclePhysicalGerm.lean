module
public import MCWDClassification.RadialCutAnalyticFrontiers
public import MCWDClassification.RegularPhysicalImageSideMass
@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- Inside the original open source, the component cut frontier is the
SAME actual circle germ, not merely a subset or a different analytic arc. -/
theorem radial_cut_frontier_eventually_eq_sphere_at_domain_point
    {W : Set ℂ} (hW : IsOpen W) (a : ℂ) {R : ℝ} (hR : 0 < R) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a)) (hpW : p ∈ W) :
    ∀ᶠ x in 𝓝 p,x ∈ frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) ↔ x ∈ sphere (0 : ℂ) R := by
  have hps := bolsch_radial_cut_relative_frontier_subset_sphere hW a 0 R ⟨hp,hpW⟩
  apply regular_analytic_arcs_germ_eq_of_eventually_subset
    (radial_cut_frontier_regular_at_domain_point hW a hR hp hpW)
    (FunctionTheory.hasRegularAnalyticArcAt_sphere hR hps)
  filter_upwards [hW.mem_nhds hpW] with x hx hxfront
  exact bolsch_radial_cut_relative_frontier_subset_sphere hW a 0 R ⟨hxfront,hx⟩

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A chart of the actual WHOLE physical image automatically flattens the
mapped original circle near every relative-boundary source point. No
source-circle/target-axis germ matching is added as a hypothesis. -/
theorem forwardComponent_relative_circle_physical_axis_germ
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) {R θ : ℝ} (hR : 0 < R)
    (hp : circleMap 0 R θ ∈ frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a) ∩
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω))
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hsource : f.representative (circleMap 0 R θ) ∈ e.source)
    (haxis : ∀ w ∈ e.source,
      w ∈ f.representative '' frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a) ↔ (e w).re = 0) :
    ∀ᶠ u in 𝓝 θ,(e (f.representative (circleMap 0 R u))).re = 0 := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hsame := MCWDClassification.radial_cut_frontier_eventually_eq_sphere_at_domain_point
    (f.forwardComponent_target_preimage_isOpen hz n hΩ) a hR hp.1 hp.2
  have hcircle : ContinuousAt (circleMap (0 : ℂ) R) θ := (continuous_circleMap (0 : ℂ) R).continuousAt
  have hreg : circleMap 0 R θ ∈ f.regularSet := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp.2.1) 0
  have hsrc := ((f.analyticOnNhd_regularSet _ hreg).continuousAt.comp hcircle).preimage_mem_nhds
    (e.open_source.mem_nhds hsource)
  filter_upwards [hcircle.eventually hsame,hsrc] with u hu husrc
  exact (haxis _ husrc).mp ⟨circleMap 0 R u,(hu.mpr (circleMap_mem_sphere 0 hR.le u)),rfl⟩

end WanderingDynamics.PlaneMeromorphicMap

