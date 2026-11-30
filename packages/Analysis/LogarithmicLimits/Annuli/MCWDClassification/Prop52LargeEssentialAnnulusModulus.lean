module
public import MCWDClassification.Prop52FixedLossModulusAlgebra
public import MCWDClassification.Prop52CoreCircleSeparation
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Actual sufficiently-large essential annular inclusion monotonicity,
in arbitrary positive round source and target radii. -/
@[expose] public section
open Set Metric Function Complex
noncomputable section
namespace MCWDClassification

/-- Positive ordered radii give positive logarithmic modulus. -/
theorem prop52_round_modulus_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < roundAnnulusModulus a b := by
  exact div_pos (Real.log_pos ((one_lt_div ha).mpr hab)) Real.two_pi_pos

/-- The positive complex scalar circle image formula is Mathlib's actual
`smul_image_sphere`, with its norm and scalar action read explicitly. -/
theorem prop52_image_positive_mul_sphere (b q : ℝ) (hb : 0 < b) :
    (fun z : ℂ => (b : ℂ)*z) '' sphere (0 : ℂ) q = sphere (0 : ℂ) (b*q) := by
  simpa only [smul_eq_mul, mul_zero, Complex.norm_of_nonneg hb.le] using
    (Metric.smul_image_sphere (Complex.ofReal_ne_zero.mpr hb.ne') (0 : ℂ) q)

/-- A single source modulus threshold suffices for every actual univalent
holomorphic essential map between positive-radius round annuli. Essentiality
is stated concretely by one source core surrounding the omitted point0. -/
theorem exists_large_essential_annulus_modulus_comparison :
    ∃ T : ℝ, 0 < T ∧ ∀ (f : ℂ → ℂ) (a b r R : ℝ),
      0 < a → a < b → 0 < r → r < R → T < roundAnnulusModulus a b →
      DifferentiableOn ℂ f {z | a < ‖z‖ ∧ ‖z‖ < b} →
      InjOn f {z | a < ‖z‖ ∧ ‖z‖ < b} →
      MapsTo f {z | a < ‖z‖ ∧ ‖z‖ < b} {z | r < ‖z‖ ∧ ‖z‖ < R} →
      (∃ q : ℝ, a < q ∧ q < b ∧
        (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) q)) →
      roundAnnulusModulus a b ≤ roundAnnulusModulus r R := by
  obtain ⟨M,hM,hcomp⟩ := exists_large_round_annulus_height_comparison
  have hM₀ : 0 < M := lt_trans (by norm_num) hM
  have hM₁ : 1 < M := lt_trans (by norm_num) hM
  refine ⟨Real.log M/Real.pi, div_pos (Real.log_pos hM₁) Real.pi_pos, ?_⟩
  intro f a b r R ha hab hr hrR hlarge hf hi hm hcore
  have hb : 0 < b := ha.trans hab
  have hR : 0 < R := hr.trans hrR
  let H := roundAnnulusModulus a b
  let K := roundAnnulusModulus r R
  have hH : 0 < H := prop52_round_modulus_pos ha hab
  have hK : 0 < K := prop52_round_modulus_pos hr hrR
  have hEa : Real.exp (-(2*Real.pi)*H) = a/b := prop52_exp_neg_two_pi_round_modulus a b ha hb
  have hEr : Real.exp (-(2*Real.pi)*K) = r/R := prop52_exp_neg_two_pi_round_modulus r R hr hR
  let c : ℂ := (R : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  let g : ℂ → ℂ := fun z => c*f ((b : ℂ)*z)
  have hscale : MapsTo (fun z : ℂ => (b : ℂ)*z)
      {z | a/b < ‖z‖ ∧ ‖z‖ < 1} {z | a < ‖z‖ ∧ ‖z‖ < b} := by
    intro z hz
    change a < ‖(b : ℂ)*z‖ ∧ ‖(b : ℂ)*z‖ < b
    rw [norm_mul,Complex.norm_of_nonneg hb.le]
    constructor
    · have hh := mul_lt_mul_of_pos_left hz.1 hb
      simpa only [mul_div_cancel₀ _ hb.ne'] using hh
    · simpa only [mul_one] using mul_lt_mul_of_pos_left hz.2 hb
  have hgd : DifferentiableOn ℂ g {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1} := by
    rw [hEa]
    exact (differentiable_const c).differentiableOn.mul
      (hf.comp ((differentiable_const (b : ℂ)).mul differentiable_id).differentiableOn hscale)
  have hgi : InjOn g {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1} := by
    rw [hEa]
    intro z hz w hw he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')
      (hi (hscale hz) (hscale hw) (mul_left_cancel₀ hc he))
  have hgm : MapsTo g {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1}
      {z | Real.exp (-(2*Real.pi)*K) < ‖z‖ ∧ ‖z‖ < 1} := by
    rw [hEa,hEr]
    intro z hz
    have hp : r < ‖f ((b : ℂ)*z)‖ ∧ ‖f ((b : ℂ)*z)‖ < R := hm (hscale hz)
    change r/R < ‖c*f ((b : ℂ)*z)‖ ∧ ‖c*f ((b : ℂ)*z)‖ < 1
    rw [norm_mul]
    have hcn : ‖c‖ = R⁻¹ := by simp only [c,norm_inv,Complex.norm_of_nonneg hR.le]
    rw [hcn,← div_eq_inv_mul]
    exact ⟨(div_lt_div_iff_of_pos_right hR).mpr hp.1,(div_lt_one hR).mpr hp.2⟩
  let q := Real.exp (-(2*Real.pi)*(H/2))
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have hh : 0 < H/2 := half_pos hH
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.two_pi_pos) hh
  have hqL : a/b < q := by
    rw [← hEa]
    apply Real.exp_lt_exp.mpr
    nlinarith [Real.pi_pos]
  have hmid : a < b*q ∧ b*q < b := by
    constructor
    · have hh := mul_lt_mul_of_pos_left hqL hb
      simpa only [mul_div_cancel₀ _ hb.ne'] using hh
    · simpa only [mul_one] using mul_lt_mul_of_pos_left hq₁ hb
  obtain ⟨q₀,haq₀,hq₀b,hsep₀⟩ := hcore
  have hne : ∀ z, a < ‖z‖ ∧ ‖z‖ < b → f z ≠ 0 := by
    intro z hz he
    have hp := (hm hz).1
    rw [he,norm_zero] at hp
    exact hr.not_gt hp
  have hsepMid : (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) (b*q)) :=
    (prop52_univalent_annulus_core_separation f a b hf hi hne q₀ (b*q)
      (ha.trans haq₀) (mul_pos hb hq) haq₀ hq₀b hmid.1 hmid.2).mp hsep₀
  have himage : g '' sphere (0 : ℂ) q = (fun z => c*z) '' (f '' sphere (0 : ℂ) (b*q)) := by
    rw [← prop52_image_positive_mul_sphere b q hb,image_image,image_image]
  have hsepG : (0 : ℂ) ∈ TauCeti.filledHull (g '' sphere (0 : ℂ) q) := by
    rw [himage]
    exact (zero_mem_filledHull_image_mul_iff _ c hc).mpr hsepMid
  exact hcomp g H K hH hK (prop52_middle_radius_small_of_height H M hM₀ hlarge)
    hgd hgi hgm hsepG

end MCWDClassification
