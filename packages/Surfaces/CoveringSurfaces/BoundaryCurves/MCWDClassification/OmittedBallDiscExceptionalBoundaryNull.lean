module
public import MCWDClassification.NonvanishingDiscRadialZeroNull
public import Mathlib.Analysis.Normed.Field.Lemmas
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory Bornology
open scoped Topology Real ENNReal
namespace MCWDClassification

/-- A holomorphic disc map whose image omits a genuine plane ball cannot
approach the exceptional source point infinity on a positive angular set.
The bounded zero-free reciprocal and its radial-zero nullity are derived.
This supplies Tsuji's single-exceptional-point universal-cover boundary
ingredient, without assuming any covering or inner-function conclusion. -/
theorem omitted_ball_holomorphic_disc_radial_infinity_null
    (p : ℂ → ℂ) (hp : DifferentiableOn ℂ p (ball 0 1))
    (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ ball (0 : ℂ) 1,δ ≤ ‖p z-a‖) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),
      ¬ Tendsto (fun r : ℝ => p (r*circleMap 0 1 θ)) (𝓝[<] 1) (cobounded ℂ) := by
  let g : ℂ → ℂ := fun z => (δ : ℂ)*(a-p z)⁻¹
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : a-p z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hh : 0 < ‖a-p z‖ := by
      rw [norm_sub_rev]
      exact hδ.trans_le (hsep z hz)
    exact hh.ne'
  have hg : DifferentiableOn ℂ g (ball 0 1) := ((hp.const_sub a).inv hne).const_mul (δ : ℂ)
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1,g z ≠ 0 := fun z hz =>
    mul_ne_zero (by exact_mod_cast hδ.ne') (inv_ne_zero (hne z hz))
  have hgb : ∀ z ∈ ball (0 : ℂ) 1,‖g z‖ ≤ 1 := by
    intro z hz
    change ‖(δ : ℂ)*(a-p z)⁻¹‖ ≤ 1
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,norm_sub_rev,←div_eq_mul_inv]
    exact (div_le_one (hδ.trans_le (hsep z hz))).mpr (hsep z hz)
  filter_upwards [nonvanishing_unit_bounded_disc_radial_zero_null g hg hg0 hgb] with θ hθ hInf
  have hInv : Tendsto (fun r : ℝ => (a-p (r*circleMap 0 1 θ))⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp ((tendsto_const_sub_cobounded a).comp hInf)
  exact hθ (by simpa only [g,mul_zero] using hInv.const_mul (δ : ℂ))

end MCWDClassification
