module
public import MCWDClassification.BoundedHarmonicRadialUniqueness

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex
open scoped Real
noncomputable section
namespace MCWDClassification

/-- A holomorphic inner disc map cannot be bounded away from zero. This
is Tsuji's bounded harmonic potential argument for an omitted ball at zero;
no range conclusion or nonconstant-map hypothesis is supplied. -/
theorem inner_disc_map_has_values_arbitrarily_near_zero
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1)
    (hinner : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)), ∃ w : ℂ,
      ‖w‖ = 1 ∧ Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ)*circleMap 0 1 θ)) radialApproach (𝓝 w)) :
    ∀ δ : ℝ, 0 < δ → ∃ z ∈ ball (0 : ℂ) 1, ‖f z‖ < δ := by
  intro δ hδ
  by_contra hnot
  push Not at hnot
  have hne : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
    intro z hz h
    have hh := hnot z hz
    rw [h, norm_zero] at hh
    exact (not_le_of_gt hδ) hh
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖f z‖) (ball 0 1) :=
    fun z hz => (hf.analyticOnNhd isOpen_ball z hz).harmonicAt_log_norm (hne z hz)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, |Real.log ‖f z‖| ≤ |Real.log δ| := by
    intro z hz
    apply abs_le.mpr
    constructor
    · exact (neg_abs_le _).trans (Real.log_le_log hδ (hnot z hz))
    · exact (Real.log_nonpos (norm_nonneg _) (hunit z hz).le).trans (abs_nonneg _)
  have hlogzero : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),
      Tendsto (fun r : Ico (0 : ℝ) 1 => Real.log ‖f ((r : ℂ)*circleMap 0 1 θ)‖) radialApproach (𝓝 0) := by
    filter_upwards [hinner] with θ hθ
    obtain ⟨w, hw, hlim⟩ := hθ
    have ht := (Real.continuousAt_log (by rw [hw]; norm_num)).tendsto.comp hlim.norm
    simpa only [hw, Real.log_one, Function.comp_def] using ht
  have hlog := bounded_harmonic_eq_zero_of_radial_zero_ae
    (fun z => Real.log ‖f z‖) hharm |Real.log δ| (abs_nonneg _) hbound hlogzero 0
    (mem_ball_self zero_lt_one)
  have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr (hne 0 (mem_ball_self zero_lt_one))
  have hone : ‖f 0‖ = 1 := by
    have hh := Real.exp_log hpos
    rw [hlog, Real.exp_zero] at hh
    exact hh.symm
  exact (ne_of_lt (hunit 0 (mem_ball_self zero_lt_one))) hone

end MCWDClassification
