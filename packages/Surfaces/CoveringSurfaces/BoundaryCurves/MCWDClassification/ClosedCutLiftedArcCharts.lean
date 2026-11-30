module
public import MCWDClassification.MeromorphicFixedArcTransverseRadii
public import MCWDClassification.RadialCutComponentClosureGerm
public import MCWDClassification.RadialTransverseTwoCoordinate
public import MCWDClassification.AnalyticArcRealCharts

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace MCWDClassification

/-- On an actual compact regular source, a closed target carrier has a
compact restricted inverse image. Sphere-valued continuity handles all
ambient pole junk values outside the given regular source. -/
theorem compact_regular_closed_target_preimage
    (f : WanderingDynamics.PlaneMeromorphicMap) {K A : Set ℂ}
    (hK : IsCompact K) (hKr : K ⊆ f.regularSet) (hA : IsCompact A) :
    IsCompact (K ∩ f.representative ⁻¹' A) := by
  have hc : IsClosed (FunctionTheory.meromorphicSphereValue f.representative ⁻¹'
      (((↑) : ℂ → OnePoint ℂ) '' A)) :=
    (hA.image OnePoint.continuous_coe).isClosed.preimage
      (FunctionTheory.continuous_meromorphicSphereValue f.normal)
  have heq : K ∩ f.representative ⁻¹' A =
      K ∩ FunctionTheory.meromorphicSphereValue f.representative ⁻¹'
        (((↑) : ℂ → OnePoint ℂ) '' A) := by
    ext p
    constructor
    · rintro ⟨hp,hpA⟩
      refine ⟨hp,?_⟩
      change FunctionTheory.meromorphicSphereValue f.representative p ∈ (((↑) : ℂ → OnePoint ℂ) '' A)
      rw [FunctionTheory.meromorphicSphereValue_of_analytic (hKr hp)]
      exact ⟨f.representative p,hpA,rfl⟩
    · rintro ⟨hp,hpA⟩
      change FunctionTheory.meromorphicSphereValue f.representative p ∈ (((↑) : ℂ → OnePoint ℂ) '' A) at hpA
      rw [FunctionTheory.meromorphicSphereValue_of_analytic (hKr hp)] at hpA
      obtain ⟨v,hv,he⟩ := hpA
      have hpa : f.representative p ∈ A := OnePoint.coe_injective he ▸ hv
      exact ⟨hp,hpa⟩
  rw [heq]
  exact hK.inter_right hc

/-- In the interior of an actual open cut, restricting a noncritical target
arc to the closed cut retains the same analytic-arc germ. -/
theorem closed_cut_target_preimage_regular_at_interior
    {f : ℂ → ℂ} {C A P : Set ℂ} (hC : IsOpen C) (hP : P.Finite)
    {p : ℂ} (hpC : p ∈ C) (hf : AnalyticAt ℂ f p) (hd : deriv f p ≠ 0)
    (hpP : f p ∉ P) (harc : FunctionTheory.HasRegularAnalyticArcAt (A \ P) (f p)) :
    FunctionTheory.HasRegularAnalyticArcAt (closure C ∩ f ⁻¹' A) p := by
  apply hasRegularAnalyticArcAt_congr_nhds
    (hasRegularAnalyticArcAt_preimage_noncritical hf hd harc)
  have hnearP : ∀ᶠ w in 𝓝 p, f w ∉ P :=
    hf.continuousAt.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds hpP)
  filter_upwards [hC.mem_nhds hpC,hnearP] with w hw hwP
  simp only [mem_preimage,Set.mem_sdiff,mem_inter_iff]
  exact ⟨fun h => ⟨subset_closure hw,h.1⟩,fun h => ⟨h.2,hwP⟩⟩

/-- At a transverse cutting-circle endpoint, the actual lifted arc inside
closure of the marked component has a HALF-AXIS chart. The closed-ball
germ is proved from the actual component, rather than supplied as a side
or half-arc hypothesis. Target endpoint points are treated separately. -/
theorem closed_radial_cut_preimage_half_axis_at_circle
    {f : ℂ → ℂ} {U W A P : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : W ⊆ U) (hP : P.Finite) (a : ℂ) {R : ℝ} (hR : 0 < R)
    {p : ℂ} (hpcl : p ∈ closure (connectedComponentIn (W ∩ ball 0 R) a))
    (hpW : p ∈ W) (hpR : p ∈ sphere 0 R) (hpP : f p ∉ P)
    (hf : ContinuousAt f p)
    (htrans : RadialTransverseAnalyticArcAt (U ∩ f ⁻¹' (A \ P)) p) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ, p ∈ q.source ∧ q p = 0 ∧
      ∀ w ∈ q.source,
        w ∈ closure (connectedComponentIn (W ∩ ball 0 R) a) ∩ f ⁻¹' A ↔
          (q w).re = 0 ∧ (q w).im ≤ 0 := by
  obtain ⟨e,t,hpe,_,hei,haxis,ht,hpt,hψ,hd⟩ := htrans
  obtain ⟨q,hpq,hqs,hq0,hcoord⟩ := exists_radial_transverse_two_coordinate
    e p t R hpe hei ht hpt hR hpR hψ hd
  have hnear := radial_cut_component_closure_germ_at_domain_point hW a hR hpcl hpW
  have hnearP : ∀ᶠ w in 𝓝 p, f w ∉ P :=
    hf.preimage_mem_nhds (hP.isClosed.isOpen_compl.mem_nhds hpP)
  have hgerm : ∀ᶠ w in 𝓝 p,
      w ∈ closure (connectedComponentIn (W ∩ ball 0 R) a) ∩ f ⁻¹' A ↔
      w ∈ (U ∩ f ⁻¹' (A \ P)) ∧ w ∈ closedBall 0 R := by
    filter_upwards [hnear,hnearP,hU.mem_nhds (hWU hpW)] with w hw hwP hwU
    rw [mem_inter_iff,hw]
    simp only [mem_preimage,Set.mem_sdiff,mem_inter_iff]
    tauto
  obtain ⟨V,hV,hVo,hpV⟩ := _root_.mem_nhds_iff.mp hgerm
  let d := q.restr V
  have hpd : p ∈ d.source := by rw [q.restr_source' V hVo]; exact ⟨hpq,hpV⟩
  refine ⟨d,hpd,hq0,?_⟩
  intro w hw
  have hwq : w ∈ q.source := (q.restr_source' V hVo ▸ hw).1
  have hwV : w ∈ V := (q.restr_source' V hVo ▸ hw).2
  have hwg :
      w ∈ closure (connectedComponentIn (W ∩ ball 0 R) a) ∩ f ⁻¹' A ↔
      w ∈ (U ∩ f ⁻¹' (A \ P)) ∧ w ∈ closedBall 0 R := hV hwV
  change (w ∈ closure (connectedComponentIn (W ∩ ball 0 R) a) ∩ f ⁻¹' A) ↔
    (q w).re = 0 ∧ (q w).im ≤ 0
  rw [hwg,haxis w (hqs hwq),(hcoord w hwq).1,(hcoord w hwq).2]
  have hball : w ∈ closedBall (0 : ℂ) R ↔ ‖w‖^2-R^2 ≤ 0 := by
    simp only [mem_closedBall,dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  exact and_congr_right (fun _ => hball)

end MCWDClassification


