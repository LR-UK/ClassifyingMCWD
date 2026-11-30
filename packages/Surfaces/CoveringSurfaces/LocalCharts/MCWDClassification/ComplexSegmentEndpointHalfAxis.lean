module
public import MCWDClassification.AnalyticSegmentArcs
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- The complex affine normalization gives literal unit-segment membership. -/
theorem complex_segment_normalized_membership {a b w : ℂ} (hab : a ≠ b) :
    w ∈ segment ℝ a b ↔ ((w-a)/(b-a)).im = 0 ∧ ((w-a)/(b-a)).re ∈ Icc (0 : ℝ) 1 := by
  let q := fun w : ℂ => (w-a)/(b-a)
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  let T : ℂ →ᵃ[ℝ] ℂ := (b-a)⁻¹ • (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ a)
  have hT (w : ℂ) : T w = q w := by simp [T,q,div_eq_mul_inv,mul_comm]
  have hqa : q a = 0 := by simp [q]
  have hqb : q b = 1 := by simp [q,hd]
  have himage : q '' segment ℝ a b = segment ℝ (0 : ℂ) 1 := by
    simpa only [hT,hqa,hqb] using image_segment ℝ T a b
  have hi : Injective q := by
    intro x y hxy
    exact sub_left_inj.mp ((div_left_inj' hd).mp hxy)
  have hpre : q ⁻¹' segment ℝ (0 : ℂ) 1 = segment ℝ a b := by
    rw [←himage,preimage_image_eq _ hi]
  rw [←hpre]
  exact mem_complex_unit_segment_iff (q w)

/-- At its first endpoint a genuine closed segment has an ACTUAL ambient
half-axis coordinate. The irrelevant far endpoint is removed by restricting
the affine parameter to values below1. -/
theorem complex_segment_endpoint_half_axis {a b : ℂ} (hab : a ≠ b) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      ∀ w ∈ e.source, w ∈ segment ℝ a b ↔ (e w).re = 0 ∧ (e w).im ≤ 0 := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  let T : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-a)).trans
    (Homeomorph.mulLeft₀ (b-a)⁻¹ (inv_ne_zero hd))
  have hT (w : ℂ) : T w = (w-a)/(b-a) := by
    change (b-a)⁻¹ * (w + -a) = _
    simp [div_eq_mul_inv,sub_eq_add_neg,mul_comm]
  let Q := T.trans (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
  let V : Set ℂ := {w | (T w).re < 1}
  have hV : IsOpen V := isOpen_Iio.preimage (Complex.continuous_re.comp T.continuous)
  let e := Q.toOpenPartialHomeomorph.restr V
  have haV : a ∈ V := by simp [V,hT]
  have hae : a ∈ e.source := by
    rw [Q.toOpenPartialHomeomorph.restr_source' V hV]
    exact ⟨mem_univ _,haV⟩
  refine ⟨e,hae,?_,?_⟩
  · change -Complex.I * T a = 0
    simp [hT]
  · intro w hw
    have hwV : (T w).re < 1 := (Q.toOpenPartialHomeomorph.restr_source' V hV ▸ hw).2
    change w ∈ segment ℝ a b ↔ (-Complex.I * T w).re = 0 ∧ (-Complex.I * T w).im ≤ 0
    rw [complex_segment_normalized_membership hab,←hT]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,neg_zero,zero_mul,neg_one_mul,neg_neg,zero_add,zero_sub]
    constructor
    · rintro ⟨hi,hr⟩
      exact ⟨hi,by linarith [hr.1]⟩
    · rintro ⟨hi,hr⟩
      exact ⟨hi,by constructor <;> linarith⟩

/-- A target carrier with an ordinary straight endpoint germ inherits the
actual segment half-axis coordinate. This is target geometry only. -/
theorem target_straight_endpoint_germ_half_axis {A : Set ℂ} {a b : ℂ}
    (hab : a ≠ b) (hgerm : ∀ᶠ w in 𝓝 a, w ∈ A ↔ w ∈ segment ℝ a b) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, a ∈ e.source ∧ e a = 0 ∧
      ∀ w ∈ e.source, w ∈ A ↔ (e w).re = 0 ∧ (e w).im ≤ 0 := by
  obtain ⟨q,haq,hq0,hq⟩ := complex_segment_endpoint_half_axis hab
  obtain ⟨V,hV,hVo,haV⟩ := _root_.mem_nhds_iff.mp hgerm
  let e := q.restr V
  refine ⟨e,?_,hq0,?_⟩
  · rw [q.restr_source' V hVo]; exact ⟨haq,haV⟩
  · intro w hw
    have hwq := (q.restr_source' V hVo ▸ hw).1
    have hwV := (q.restr_source' V hVo ▸ hw).2
    have hg : w ∈ A ↔ w ∈ segment ℝ a b := hV hwV
    exact hg.trans (hq w hwq)

end MCWDClassification

