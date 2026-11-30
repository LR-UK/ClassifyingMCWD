module
public import MCWDClassification.MeromorphicMovingCutEnergy
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The existing meromorphic nonconstancy theorem and the existing mean
value theorem produce a noncritical point in every nonempty open regular
source. No isolated-critical-point theorem is reproved here. -/
theorem exists_noncritical_in_regular_open
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {G : Set ℂ} (hG : IsOpen G) (hne : G.Nonempty) (hreg : G ⊆ f.regularSet) :
    ∃ w ∈ G, deriv f.representative w ≠ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hx
  have hf : DifferentiableOn ℂ f.representative (ball x ε) :=
    (f.analyticOnNhd_regularSet.mono (hball.trans hreg)).differentiableOn
  have heq (w : ℂ) (hw : w ∈ ball x ε) : f.representative w = f.representative x :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x ε).isPreconnected hf
      (fun v hv => hnot v (hball hv)) hw (mem_ball_self hε)
  exact f.not_eventually_const hn x
    (eventually_of_mem (ball_mem_nhds x hε) heq)

/-- An ACTUAL marked target-preimage radial cut has positive spherical
energy. Nonconstancy and the marked source point supply this input to
Bolsch's weighted theorem; it is not an extra dynamical hypothesis. -/
theorem forwardComponent_target_exists_positive_radial_cut_energy
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) :
    ∃ R : ℝ, 0 < R ∧ 0 < ∫ w in connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a,
      (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w) ^ 2 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let R : ℝ := ‖a‖ + 1
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let δ := NoWanderingDomains.sphericalDeriv
    (FunctionTheory.meromorphicSphereValue f.representative)
  have hR : 0 < R := by dsimp [R]; positivity
  have haBall : a ∈ ball (0 : ℂ) R := by simp only [mem_ball, dist_zero_right, R]; linarith
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn ⟨ha, haBall⟩
  have hCU : C ⊆ U := (connectedComponentIn_subset _ _).trans
    (inter_subset_left.trans inter_subset_left)
  have hUreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  obtain ⟨w, hw, hwd⟩ := f.exists_noncritical_in_regular_open hn hC ⟨a, haC⟩ (hCU.trans hUreg)
  have hδw : 0 < δ w := by
    change 0 < NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w
    rw [f.sphericalDeriv_sphereValue_eq (hUreg (hCU hw))]
    exact div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hwd)) (by positivity)
  have hδc : ContinuousOn δ C :=
    (f.continuousOn_sphericalDeriv_regular_open (f.forwardComponent z n) hUreg).mono hCU
  let A := C ∩ δ ⁻¹' Ioi (0 : ℝ)
  have hAo : IsOpen A := hδc.isOpen_inter_preimage hC isOpen_Ioi
  have hAne : A.Nonempty := ⟨w, hw, hδw⟩
  have hsub : A ⊆ Function.support (fun w => δ w ^ 2) ∩ C := by
    intro v hv
    refine ⟨?_, hv.1⟩
    change δ v ^ 2 ≠ 0
    exact pow_ne_zero 2 (ne_of_gt hv.2)
  have hp : 0 < volume (Function.support (fun w => δ w ^ 2) ∩ C) :=
    ((hAo.measure_pos_iff volume).mpr hAne).trans_le (measure_mono hsub)
  have hi : IntegrableOn (fun w => δ w ^ 2) C :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.2.mono_set
      subset_closure
  exact ⟨R, hR, (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) hi).mpr hp⟩

end WanderingDynamics.PlaneMeromorphicMap
