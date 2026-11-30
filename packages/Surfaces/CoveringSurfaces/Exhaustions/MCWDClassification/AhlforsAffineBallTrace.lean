module
public import MCWDClassification.AhlforsLocalArcTrace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- The original fixed affine-arc spherical speed integral on its actual
parameter subset. No replacement by image measure or chordal distance. -/
def affineSphericalTrace (x v : ℂ) (J : Set ℝ) (S : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ t in J ∩ {t : ℝ | x+t • v ∈ S},
    ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ

/-- Retain the existing local affine trace proof with its actual geometric
input exposed: containment of the charged set in a known closed ball. -/
theorem ball_subset_affine_trace_parameter_bound
    {S : Set ℂ} {p : ℂ} {L : ℝ} (_hL : 0 ≤ L)
    (hfill : S ⊆ closedBall p L) (x v : ℂ) (hv : v ≠ 0) :
    volume {t : ℝ | x + t • v ∈ S} ≤
      ENNReal.ofReal (4*L/‖v‖) := by
  let A := {t : ℝ | x+t • v ∈ S}
  change volume A ≤ _
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hA : A.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hA
    have h₀ : dist (x+t₀ • v) p ≤ L := hfill ht₀
    have hsub : A ⊆ closedBall t₀ (2*L/‖v‖) := by
      intro t ht
      have htball : dist (x+t • v) p ≤ L := hfill ht
      have hd : dist (x+t • v) (x+t₀ • v) ≤ 2*L := by
        calc
          _ ≤ dist (x+t • v) p + dist p (x+t₀ • v) := dist_triangle _ _ _
          _ ≤ L+L := add_le_add htball (by simpa only [dist_comm] using h₀)
          _ = _ := by ring
      have heq : dist (x+t • v) (x+t₀ • v) = |t-t₀| * ‖v‖ := by
        rw [dist_eq_norm]
        have hh : (x+t • v)-(x+t₀ • v) = (t-t₀) • v := by module
        rw [hh,norm_smul,Real.norm_eq_abs]
      rw [heq] at hd
      change dist t t₀ ≤ _
      rw [Real.dist_eq]
      exact (le_div_iff₀ hn).mpr hd
    apply (measure_mono hsub).trans_eq
    rw [Real.volume_closedBall]
    congr 1
    ring
  · rw [not_nonempty_iff_eq_empty.mp hA,measure_empty]
    exact zero_le

theorem ball_subset_affine_trace_length_bound
    {S : Set ℂ} {p : ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hfill : S ⊆ closedBall p L) (x v : ℂ) (hv : v ≠ 0) :
    ENNReal.ofReal ‖v‖ *
      volume {t : ℝ | x+t • v ∈ S} ≤
        ENNReal.ofReal (4*L) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  calc
    _ ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal (4*L/‖v‖) :=
      mul_le_mul' le_rfl (ball_subset_affine_trace_parameter_bound hL hfill x v hv)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      field_simp

theorem ball_subset_affine_spherical_trace_bound
    {S : Set ℂ} {p : ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hfill : S ⊆ closedBall p L) (x v : ℂ) (hv : v ≠ 0)
    (J : Set ℝ) :
    (∫⁻ t in J ∩ {t : ℝ | x+t • v ∈ S},
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ) ≤
        ENNReal.ofReal (8*L) := by
  let A := {t : ℝ | x+t • v ∈ S}
  let speed := fun t : ℝ =>
    ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ
  have hs (t : ℝ) : speed t ≤ ENNReal.ofReal (2*‖v‖) := by
    have hd : HasDerivAt (fun u : ℝ => x+u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    dsimp only [speed]
    rw [← ofReal_norm,norm_deriv_stereoEmbed_coe_curve hd.differentiableAt,hd.deriv]
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 < (1 : ℝ)+‖x+t • v‖^2 := by positivity
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_nonneg ‖x+t • v‖,norm_nonneg v]
  change (∫⁻ t in J ∩ A,speed t) ≤ _
  calc
    _ ≤ ∫⁻ t in A,speed t := lintegral_mono_set inter_subset_right
    _ ≤ ∫⁻ _t in A,ENNReal.ofReal (2*‖v‖) := lintegral_mono hs
    _ = 2 * (ENNReal.ofReal ‖v‖ * volume A) := by
      simp only [lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_ofNat,mul_assoc]
    _ ≤ 2 * ENNReal.ofReal (4*L) :=
      mul_le_mul' le_rfl (ball_subset_affine_trace_length_bound hL hfill x v hv)
    _ = _ := by rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)];congr 1;ring


end MCWDClassification
