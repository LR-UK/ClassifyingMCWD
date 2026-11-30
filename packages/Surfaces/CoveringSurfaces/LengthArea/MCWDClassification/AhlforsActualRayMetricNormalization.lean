module
public import MCWDClassification.AhlforsTwoRayMetricChart
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ENNReal
namespace MCWDClassification

/-- Two distinct actual unit outward directions have opposite nonzero real
coordinates after division by their difference. Equal norms, rather than an
angle choice or a chart premise, prove the normalization. -/
theorem distinct_unit_rays_normalized_coordinates {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    (u/(u-v)).re = 1/2 ∧ (v/(u-v)).re = -(1/2) ∧
      (u/(u-v)).im = (v/(u-v)).im := by
  have hd : u-v ≠ 0 := sub_ne_zero.mpr huv
  have heq : u/(u-v)-v/(u-v) = 1 := by rw [←sub_div,div_self hd]
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.sub_re,Complex.one_re] at hre
  simp only [Complex.sub_im,Complex.one_im] at him
  have hn : ‖u/(u-v)‖ = ‖v/(u-v)‖ := by rw [norm_div,norm_div,hu,hv]
  have hs := congrArg (fun t : ℝ => t^2) hn
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at hs
  have hieq : (u/(u-v)).im = (v/(u-v)).im := by linarith
  have hbr : (v/(u-v)).re = (u/(u-v)).re-1 := by linarith
  rw [hieq,hbr] at hs
  refine ⟨?_,?_,hieq⟩ <;> nlinarith

/-- Exact graph description of a ray whose normalized real coordinate is
one half. The converse constructs the actual nonnegative ray parameter. -/
theorem positive_half_ray_graph {a z : ℂ} (ha : a.re = 1/2) :
    (∃ t : ℝ,0 ≤ t ∧ z = t • a) ↔ 0 ≤ z.re ∧ z.im = 2*a.im*z.re := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,ha]
    constructor <;> nlinarith
  · rintro ⟨hr,hi⟩
    refine ⟨2*z.re,by positivity,?_⟩
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul,ha];ring
    · simp only [Complex.smul_im,smul_eq_mul];nlinarith

/-- Exact graph description of the other normalized outward ray. -/
theorem negative_half_ray_graph {a z : ℂ} (ha : a.re = -(1/2)) :
    (∃ t : ℝ,0 ≤ t ∧ z = t • a) ↔ z.re ≤ 0 ∧ z.im = (-2*a.im)*z.re := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,ha]
    constructor <;> nlinarith
  · rintro ⟨hr,hi⟩
    refine ⟨-2*z.re,by nlinarith,?_⟩
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul,ha];ring
    · simp only [Complex.smul_im,smul_eq_mul];nlinarith

/-- Division by a nonzero complex number preserves the ACTUAL ray carrier,
including its endpoint and nonnegative parameter. -/
theorem ray_parameter_div_iff (z u d : ℂ) (hd : d ≠ 0) :
    (∃ t : ℝ,0 ≤ t ∧ z/d = t • (u/d)) ↔ ∃ t : ℝ,0 ≤ t ∧ z = t • u := by
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨t,ht,?_⟩
    have hh := congrArg (fun w : ℂ => w*d) he
    simpa only [div_mul_cancel₀ _ hd,smul_mul_assoc] using hh
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,smul_div_assoc t u d⟩

/-- The explicit two-slope metric chart straightens two ACTUAL distinct
unit outward rays. Thus its use does not assume an already straightened
corner or a Lipschitz chart as input. -/
theorem actual_unit_rays_metric_chart_axis {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (z : ℂ) :
    (twoRayMetricChart (-2*(u/(u-v)).im) (2*(u/(u-v)).im) (z/(u-v))).im = 0 ↔
      (∃ t : ℝ,0 ≤ t ∧ z = t • u) ∨ (∃ t : ℝ,0 ≤ t ∧ z = t • v) := by
  obtain ⟨ha,hb,him⟩ := distinct_unit_rays_normalized_coordinates hu hv huv
  rw [twoRayMetricChart_axis]
  have hleft := negative_half_ray_graph (z := z/(u-v)) hb
  have hright := positive_half_ray_graph (z := z/(u-v)) ha
  rw [←him] at hleft
  rw [←hleft,←hright,ray_parameter_div_iff z v (u-v) (sub_ne_zero.mpr huv),
    ray_parameter_div_iff z u (u-v) (sub_ne_zero.mpr huv)]
  exact or_comm

/-- From actual two-ray data, construct a global chart with BOTH metric
bounds and the exact boundary-axis identity. The remaining polygon adapter
must identify a polygon vertex germ with these actual outward directions. -/
theorem exists_actual_unit_ray_bilipschitz_chart {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    let a := -2*(u/(u-v)).im
    let b := 2*(u/(u-v)).im
    ∃ e : ℂ ≃ₜ ℂ,e 0 = 0 ∧
      (∀ z,e z = twoRayMetricChart a b (z/(u-v))) ∧
      LipschitzWith ((1+twoRaySlopeBound a b)*‖(u-v)⁻¹‖₊) e ∧
      LipschitzWith (‖u-v‖₊*(1+twoRaySlopeBound a b)) e.symm ∧
      ∀ z,(e z).im = 0 ↔
        (∃ t : ℝ,0 ≤ t ∧ z = t • u) ∨ (∃ t : ℝ,0 ≤ t ∧ z = t • v) := by
  let a := -2*(u/(u-v)).im
  let b := 2*(u/(u-v)).im
  have hd : u-v ≠ 0 := sub_ne_zero.mpr huv
  let D : ℂ ≃ₜ ℂ := {
    toEquiv := {
      toFun := fun z => z/(u-v)
      invFun := fun z => z*(u-v)
      left_inv := fun z => div_mul_cancel₀ z hd
      right_inv := fun z => mul_div_cancel_right₀ z hd }
    continuous_toFun := continuous_id.div_const _
    continuous_invFun := continuous_id.mul_const _ }
  have hD : LipschitzWith ‖(u-v)⁻¹‖₊ D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x/(u-v)) (y/(u-v)) ≤ ‖(u-v)⁻¹‖*dist x y
    rw [dist_eq_norm,dist_eq_norm,←sub_div,div_eq_mul_inv,norm_mul,mul_comm]
  have hDi : LipschitzWith ‖u-v‖₊ D.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x*(u-v)) (y*(u-v)) ≤ ‖u-v‖*dist x y
    rw [dist_eq_norm,dist_eq_norm,←sub_mul,norm_mul,mul_comm]
  let e := D.trans (twoRayMetricChart a b)
  refine ⟨e,?_,fun _ => rfl,?_,?_,?_⟩
  · change twoRayMetricChart a b (0/(u-v)) = 0
    rw [zero_div,twoRayMetricChart_zero]
  · exact (twoRayMetricChart_lipschitz a b).comp hD
  · exact hDi.comp (twoRayMetricChart_symm_lipschitz a b)
  · exact actual_unit_rays_metric_chart_axis hu hv huv
end MCWDClassification
