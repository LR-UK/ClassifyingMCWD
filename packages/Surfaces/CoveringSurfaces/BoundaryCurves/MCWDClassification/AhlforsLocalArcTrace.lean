module
public import MCWDClassification.AhlforsSphericalChartMetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- The parameter measure cut out on a fixed nonconstant affine line by an
actual filled curve is bounded by its variation. This is the straight-arc
local input of Ahlfors section3; the constant is deliberately coarse. -/
theorem filled_curve_affine_trace_parameter_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a L : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) (x v : ℂ) (hv : v ≠ 0) :
    volume {t : ℝ | x + t • v ∈ ComplexApproximation.fill (γ '' s)} ≤
      ENNReal.ofReal (4*L/‖v‖) := by
  let A := {t : ℝ | x+t • v ∈ ComplexApproximation.fill (γ '' s)}
  change volume A ≤ _
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  by_cases hA : A.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hA
    have hfill := filled_curve_subset_closedBall_of_variation ha hL hvar
    have h₀ : dist (x+t₀ • v) (γ a) ≤ L := hfill ht₀
    have hsub : A ⊆ closedBall t₀ (2*L/‖v‖) := by
      intro t ht
      have htball : dist (x+t • v) (γ a) ≤ L := hfill ht
      have hd : dist (x+t • v) (x+t₀ • v) ≤ 2*L := by
        calc
          _ ≤ dist (x+t • v) (γ a) + dist (γ a) (x+t₀ • v) := dist_triangle _ _ _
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

/-- Euclidean length on any fixed affine line, including only the portion
inside the actual filling. The speed factor cancels the choice of affine
parameter, so the constant is independent of the nonzero line direction. -/
theorem filled_curve_affine_trace_length_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a L : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) (x v : ℂ) (hv : v ≠ 0) :
    ENNReal.ofReal ‖v‖ *
      volume {t : ℝ | x+t • v ∈ ComplexApproximation.fill (γ '' s)} ≤
        ENNReal.ofReal (4*L) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  calc
    _ ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal (4*L/‖v‖) :=
      mul_le_mul' le_rfl (filled_curve_affine_trace_parameter_bound ha hL hvar x v hv)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      field_simp

/-- Actual spherical speed on the part of a fixed affine arc inside a
filled curve has a local linear bound. J may restrict to any parameter
subarc; the integral retains its parametrization and every traversal. -/
theorem filled_curve_affine_spherical_trace_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a L : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) (x v : ℂ) (hv : v ≠ 0)
    (J : Set ℝ) :
    (∫⁻ t in J ∩ {t : ℝ | x+t • v ∈ ComplexApproximation.fill (γ '' s)},
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ) ≤
        ENNReal.ofReal (8*L) := by
  let A := {t : ℝ | x+t • v ∈ ComplexApproximation.fill (γ '' s)}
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
      mul_le_mul' le_rfl (filled_curve_affine_trace_length_bound ha hL hvar x v hv)
    _ = _ := by rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)];congr 1;ring

/-- The preceding actual fixed-arc estimate, charged to spherical variation
of the enclosing curve in a fixed bounded chart, as required by the local
metric step. The finite-family/global relative separator is not assumed. -/
theorem spherical_filled_curve_affine_trace_linear_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a M L : ℝ} (ha : a ∈ s)
    (hM : 0 ≤ M) (hγ : ∀ t ∈ s,‖γ t‖ ≤ M) (hL : 0 ≤ L)
    (hvar : eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) s ≤
      ENNReal.ofReal L) (x v : ℂ) (hv : v ≠ 0) (J : Set ℝ) :
    (∫⁻ t in J ∩ {t : ℝ | x+t • v ∈ ComplexApproximation.fill (γ '' s)},
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ) ≤
        ENNReal.ofReal (8*((1+M^2)/2)*L) := by
  let c : ℝ := (1+M^2)/2
  have hc : 0 ≤ c := by dsimp [c];positivity
  have hv' : eVariationOn γ s ≤ ENNReal.ofReal (c*L) := by
    have hh := (euclidean_variation_le_spherical_on_bounded_chart hM hγ).trans
      (mul_le_mul' le_rfl hvar)
    simpa only [c,← ENNReal.ofReal_mul hc] using hh
  have hh := filled_curve_affine_spherical_trace_bound ha (mul_nonneg hc hL) hv' x v hv J
  simpa only [c,mul_assoc] using hh
end MCWDClassification
