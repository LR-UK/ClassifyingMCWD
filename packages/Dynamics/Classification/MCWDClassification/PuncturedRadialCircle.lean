module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The radial direction from a point, on its punctured plane. -/
def puncturedRadialCircle (q : ℂ) (z : {z : ℂ // z ≠ q}) : Circle :=
  ⟨‖(z : ℂ) - q‖⁻¹ • ((z : ℂ) - q), by
    have hn : ‖(z : ℂ) - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.property)
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hn]⟩

theorem continuous_puncturedRadialCircle (q : ℂ) : Continuous (puncturedRadialCircle q) := by
  change Continuous (fun z : {z : ℂ // z ≠ q} =>
    (⟨‖(z : ℂ) - q‖⁻¹ • ((z : ℂ) - q), _⟩ : sphere (0 : ℂ) 1))
  apply Continuous.subtype_mk
  have hc : Continuous (fun z : {z : ℂ // z ≠ q} => (z : ℂ) - q) :=
    continuous_subtype_val.sub continuous_const
  exact (hc.norm.inv₀ (fun z => by
    change ‖(z : ℂ) - q‖ ≠ 0
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.property))).smul hc

/-- From a point inside the unit disc, different points of the unit circle
have different radial directions. This is the convexity step used with a
Jordan normalisation; it needs no differentiability of the Jordan curve. -/
theorem radial_direction_injOn_unitSphere {q : ℂ} (hq : ‖q‖ < 1) :
    InjOn (fun z : ℂ => ‖z - q‖⁻¹ • (z - q)) (sphere (0 : ℂ) 1) := by
  have haux : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖x - q‖ ≤ ‖y - q‖ →
      ‖x - q‖⁻¹ • (x - q) = ‖y - q‖⁻¹ • (y - q) → x = y := by
    intro x y hx1 hy1 hle h
    have hxq : x ≠ q := by intro he; subst x; linarith
    have hyq : y ≠ q := by intro he; subst y; linarith
    have ha : 0 < ‖x - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
    have hb : 0 < ‖y - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyq)
    have hxy : x - q = (‖x - q‖ / ‖y - q‖) • (y - q) := by
      have H := congrArg (fun z : ℂ => ‖x - q‖ • z) h
      simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, div_eq_mul_inv] using H
    by_cases he : ‖x - q‖ = ‖y - q‖
    · rw [he, div_self hb.ne', one_smul] at hxy
      exact sub_left_injective hxy
    have ht0 : 0 ≤ ‖x - q‖ / ‖y - q‖ := div_nonneg ha.le hb.le
    have ht1 : ‖x - q‖ / ‖y - q‖ < 1 := (div_lt_one hb).mpr (lt_of_le_of_ne hle he)
    let t := ‖x - q‖ / ‖y - q‖
    have heq : x = (1 - t) • q + t • y := by
      calc
        x = (x - q) + q := by abel
        _ = t • (y - q) + q := by rw [hxy]
        _ = (1 - t) • q + t • y := by rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖x‖ ≤ (1 - t) * ‖q‖ + t * ‖y‖ := by
      rw [heq]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1.le), abs_of_nonneg ht0])
    rw [hx1, hy1] at hnorm
    have : (1 - t) * ‖q‖ < (1 - t) * 1 :=
      mul_lt_mul_of_pos_left hq (sub_pos.mpr ht1)
    linarith
  intro x hx y hy h
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  rcases le_total ‖x - q‖ ‖y - q‖ with hle | hle
  · exact haux x y hx1 hy1 hle h
  · exact (haux y x hy1 hx1 hle h.symm).symm

end MCWDClassification
