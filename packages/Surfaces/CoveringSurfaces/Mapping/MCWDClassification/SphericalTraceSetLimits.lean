module
public import MCWDClassification.InnerApproximationWeightedLimits
public import MCWDClassification.AhlforsAffineBallTrace
public import MCWDClassification.BoundedSphericalTargetArea
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Filter Metric Bornology
open scoped Topology ENNReal
namespace MCWDClassification
/-- Measurability of the ORIGINAL fixed-affine spherical speed, derived
from the actual stereoEmbed derivative formula, not a trace measure on its
image. The original parameter multiplicity is retained. -/
theorem measurable_affine_spherical_speed (x v : ℂ) :
    Measurable (fun t : ℝ =>
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ) := by
  have heq : (fun t : ℝ =>
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ) =
      fun t : ℝ => ENNReal.ofReal (2*‖v‖/(1+‖x+t • v‖^2)) := by
    funext t
    have hd : HasDerivAt (fun u : ℝ => x+u • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    rw [←ofReal_norm,norm_deriv_stereoEmbed_coe_curve hd.differentiableAt,hd.deriv]
  rw [heq]
  apply ENNReal.continuous_ofReal.measurable.comp
  fun_prop

/-- The existing fixed-affine trace is a set integral on the ORIGINAL
parameter space with the ORIGINAL restricted volume, even for an arbitrary
parameter subset J. No image-measure substitution is made. -/
theorem affineSphericalTrace_eq_parameter_setIntegral
    (x v : ℂ) (J : Set ℝ) {S : Set ℂ} (hS : MeasurableSet S) :
    affineSphericalTrace x v J S =
      ∫⁻ t in (fun t : ℝ => x+t • v) ⁻¹' S,
        ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ
        ∂(volume.restrict J) := by
  have hm : Measurable (fun t : ℝ => x+t • v) := by fun_prop
  have hpre : {t : ℝ | x+t • v ∈ S} = (fun t : ℝ => x+t • v) ⁻¹' S := by
    ext t
    simp
  unfold affineSphericalTrace
  rw [hpre,Measure.restrict_restrict (hS.preimage hm),inter_comm J]

/-- ORIGINAL affine-trace convergence under actual pointwise eventual
membership, dominated on the SAME bounded ambient target. This remains
valid when the fixed affine line lies along a physical slit. -/
theorem tendsto_affineSphericalTrace_of_eventual_mem_iff
    {Ω W : Set ℂ} {A : ℕ → Set ℂ}
    (hΩ : MeasurableSet Ω) (hbΩ : IsBounded Ω) (hW : MeasurableSet W)
    (hA : ∀ n,MeasurableSet (A n)) (hWΩ : W ⊆ Ω) (hAΩ : ∀ n,A n ⊆ Ω)
    (hevent : ∀ z,∀ᶠ n in atTop,z ∈ A n ↔ z ∈ W)
    (x v : ℂ) (hv : v ≠ 0) (J : Set ℝ) :
    Tendsto (fun n => affineSphericalTrace x v J (A n)) atTop
      (𝓝 (affineSphericalTrace x v J W)) := by
  let F := fun t : ℝ => x+t • v
  have hF : Measurable F := by dsimp only [F];fun_prop
  let g := fun t : ℝ =>
    ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((x+u • v : ℂ) : OnePoint ℂ)) t‖ₑ
  have hfinite : (∫⁻ t in F ⁻¹' Ω,g t ∂(volume.restrict J)) ≠ ∞ := by
    dsimp only [F,g]
    rw [←affineSphericalTrace_eq_parameter_setIntegral x v J hΩ]
    obtain ⟨M,hM,hbound⟩ := hbΩ.exists_pos_norm_le
    have hball : Ω ⊆ closedBall (0 : ℂ) M := by
      intro z hz
      simpa only [mem_closedBall,dist_zero_right] using hbound z hz
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ball_subset_affine_spherical_trace_bound hM.le hball x v hv J)
  have ht := tendsto_weighted_setIntegral_of_eventual_mem_iff (volume.restrict J)
    (hΩ.preimage hF) (hW.preimage hF) (fun n => (hA n).preimage hF)
    (preimage_mono hWΩ) (fun n => preimage_mono (hAΩ n)) g
    (measurable_affine_spherical_speed x v) hfinite (fun t => hevent (F t))
  dsimp only [F,g] at ht
  simpa only [←affineSphericalTrace_eq_parameter_setIntegral x v J (hA _),
    ←affineSphericalTrace_eq_parameter_setIntegral x v J hW] using ht

/-- Spherical-area convergence with the SAME fixed unit-sphere density,
under actual eventual membership. Finiteness follows from bounded target
geometry and the proved density bound4, not an assumed area bound. -/
theorem tendsto_spherical_area_of_eventual_mem_iff
    {Ω W : Set ℂ} {A : ℕ → Set ℂ}
    (hΩ : MeasurableSet Ω) (hbΩ : IsBounded Ω) (hW : MeasurableSet W)
    (hA : ∀ n,MeasurableSet (A n)) (hWΩ : W ⊆ Ω) (hAΩ : ∀ n,A n ⊆ Ω)
    (hevent : ∀ z,∀ᶠ n in atTop,z ∈ A n ↔ z ∈ W) :
    Tendsto (fun n => ∫⁻ z in A n,ENNReal.ofReal (4/(1+‖z‖^2)^2)) atTop
      (𝓝 (∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2))) := by
  have hvol : volume Ω < ∞ := hbΩ.measure_lt_top
  have hfinite : (∫⁻ z in Ω,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hvol.ne)
    calc
      _ ≤ ∫⁻ _z in Ω,(4 : ℝ≥0∞) :=
        lintegral_mono (fun z => (unit_spherical_plane_density_pos_le_four z).2)
      _ = _ := by simp only [lintegral_const,Measure.restrict_apply_univ]
  exact tendsto_weighted_setIntegral_of_eventual_mem_iff volume hΩ hW hA hWΩ hAΩ
    (fun z => ENNReal.ofReal (4/(1+‖z‖^2)^2)) measurable_unit_spherical_plane_density hfinite hevent
end MCWDClassification
