module
public import MCWDClassification.TwoSegmentInteriorCornerCharts
public import MCWDClassification.NoncriticalTopologicalAxisPullbacks
public import MCWDClassification.MeromorphicCutInteriorAnalyticArcs

@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace WanderingDynamics.PlaneMeromorphicMap

/-- An ACTUAL interior corner of a target polygonal crosscut lifts to a
FULL topological axis chart of the SAME compact source carrier. The target
input is ordinary two-segment geometry; the source chart/noncritical inverse
and local component-closure germ are DERIVED. This is NOT a half-line or
analytic-at-corner assertion; actual endpoint charts remain separate. -/
theorem forwardComponent_interior_two_segment_corner_axis_chart
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) (R : ℝ) (A : Set ℂ)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ} (hp : p ∈ connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)
    (hpA : f.representative p ∈ A) (c v w : Schoenflies.Plane)
    (hfp : f.representative p = planeComplexEquiv c) (hcv : c ≠ v) (hcw : c ≠ w)
    (hinter : segment ℝ c v ∩ segment ℝ c w = {c})
    (hgerm : ∀ᶠ y in 𝓝 (planeComplexEquiv c),y ∈ A ↔
      EremenkosConjecture.complexPlaneHomeomorph y ∈ segment ℝ c v ∪ segment ℝ c w) :
    let C := connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    ∃ e : OpenPartialHomeomorph ℂ ℂ,p ∈ e.source ∧ e p = 0 ∧
      ∀ x ∈ e.source,x ∈ K ↔ (e x).re = 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have hCU : C ⊆ U := (connectedComponentIn_subset _ _).trans
    (inter_subset_left.trans inter_subset_left)
  have hpU : p ∈ U := hCU hp
  have hd : deriv f.representative p ≠ 0 := by
    intro hzero
    exact disjoint_left.mp havoid hpA ⟨p,⟨hpU,hzero⟩,rfl⟩
  have hreg : U ⊆ f.regularSet := by
    intro x hx
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0
  obtain ⟨e,he,he0,heaxis⟩ := MCWDClassification.exists_two_segment_corner_axis_coordinate
    c v w hcv hcw hinter hgerm
  obtain ⟨q,hpq,hq0,hqaxis⟩ := MCWDClassification.exists_axis_coordinate_restricted_preimage_noncritical
    (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hreg) hpU hd e
    (hfp.symm ▸ he) (by rw [hfp];exact he0) heaxis
  apply MCWDClassification.exists_axis_coordinate_of_eventually_eq q hpq hq0 hqaxis
  filter_upwards [hC.mem_nhds hp] with x hx
  have hxU := hCU hx
  have hxcl := subset_closure hx
  change (x ∈ U ∧ f.representative x ∈ A) ↔ (x ∈ closure C ∧ f.representative x ∈ A)
  simp only [hxU,hxcl,true_and]

/-- Interior corners have actual real-line charts and two sides on the SAME source carrier; they are not added to the true endpoint half-line set. -/
theorem forwardComponent_interior_two_segment_corner_real_chart_and_plaque
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) (R : ℝ) (A : Set ℂ)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ} (hp : p ∈ connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a)
    (hpA : f.representative p ∈ A) (c v w : Schoenflies.Plane)
    (hfp : f.representative p = planeComplexEquiv c) (hcv : c ≠ v) (hcw : c ≠ w)
    (hinter : segment ℝ c v ∩ segment ℝ c w = {c})
    (hgerm : ∀ᶠ y in 𝓝 (planeComplexEquiv c),y ∈ A ↔
      EremenkosConjecture.complexPlaneHomeomorph y ∈ segment ℝ c v ∪ segment ℝ c w) :
    let C := connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    let K := closure C ∩ f.representative ⁻¹' A
    p ∈ K ∧ (∃ e : OpenPartialHomeomorph K ℝ,∀ h : p ∈ K,(⟨p,h⟩ : K) ∈ e.source) ∧
      Nonempty (MCWDClassification.TwoSidedCurvePlaque K p) := by
  let C := connectedComponentIn
    (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  obtain ⟨e,he,he0,heaxis⟩ := f.forwardComponent_interior_two_segment_corner_axis_chart
    hz n hΩ a R A havoid hp hpA c v w hfp hcv hcw hinter hgerm
  have hpK : p ∈ K := ⟨subset_closure hp,hpA⟩
  obtain ⟨q,hq⟩ := MCWDClassification.real_chart_on_subtype_of_axis_coordinate e K ⟨p,hpK⟩ he heaxis
  exact ⟨hpK,⟨q,fun _ => hq⟩,
    MCWDClassification.nonempty_twoSidedCurvePlaque_of_axis_coordinate e he he0 heaxis⟩
end WanderingDynamics.PlaneMeromorphicMap


