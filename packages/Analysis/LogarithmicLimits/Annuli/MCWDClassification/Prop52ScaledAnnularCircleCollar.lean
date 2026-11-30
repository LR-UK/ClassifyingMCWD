module
public import MCWDClassification.Prop52FilledHullNormalization

/-! Rescaling the one universal annular collar around an arbitrary core
circle. The target normalization and filled-hull transport are proved. -/
@[expose] public section
open Set Filter Metric Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Positive real dilation sends the unit circle onto the circle of its
exact radius. -/
theorem image_mul_positive_unit_sphere (ρ : ℝ) (hρ : 0 < ρ) :
    (fun z : ℂ => (ρ : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) ρ := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_of_nonneg hρ.le,
      hzn, mul_one]
  · intro hw
    have hwn : ‖w‖ = ρ := by simpa only [mem_sphere, dist_zero_right] using hw
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    refine ⟨w / (ρ : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_of_nonneg hρ.le,
        hwn, div_self hρ.ne']
    · field_simp

/-- The SAME universal collar radius bounds each core-circle image up to
its value at the marked positive-real point. This is the rescaling step
used twice in the fixed-additive-loss proof. -/
theorem exists_uniform_scaled_annular_circle_collar :
    ∃ M : ℝ, 4 < M ∧ ∀ (f : ℂ → ℂ) (α β ρ : ℝ),
      0 < ρ → α < ρ/M → ρ*M < β →
      DifferentiableOn ℂ f {z | α < ‖z‖ ∧ ‖z‖ < β} →
      InjOn f {z | α < ‖z‖ ∧ ‖z‖ < β} →
      (∀ z, α < ‖z‖ → ‖z‖ < β → f z ≠ 0) →
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) ρ) →
      ∀ z ∈ sphere (0 : ℂ) ρ,
        ‖f (ρ : ℂ)‖/2 < ‖f z‖ ∧ ‖f z‖ < 2*‖f (ρ : ℂ)‖ := by
  obtain ⟨M, hM, hcollar⟩ := exists_uniform_annular_unit_circle_collar
  have hM₀ : 0 < M := lt_trans (by norm_num) hM
  have hM₁ : 1 < M := lt_trans (by norm_num) hM
  refine ⟨M, hM, ?_⟩
  intro f α β ρ hρ hα hβ hf hi hne hsep
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hmaps : MapsTo (fun z : ℂ => (ρ : ℂ)*z)
      {z | 1/M < ‖z‖ ∧ ‖z‖ < M} {z | α < ‖z‖ ∧ ‖z‖ < β} := by
    intro z hz
    change α < ‖(ρ : ℂ)*z‖ ∧ ‖(ρ : ℂ)*z‖ < β
    rw [norm_mul, Complex.norm_of_nonneg hρ.le]
    constructor
    · have hh := mul_lt_mul_of_pos_left hz.1 hρ
      have he : ρ*(1/M) = ρ/M := by ring
      rw [he] at hh
      exact hα.trans hh
    · exact (mul_lt_mul_of_pos_left hz.2 hρ).trans hβ
  have hρmem : α < ‖(ρ : ℂ)‖ ∧ ‖(ρ : ℂ)‖ < β := by
    have h1 : (1 : ℂ) ∈ {z : ℂ | 1/M < ‖z‖ ∧ ‖z‖ < M} := by
      simp only [mem_ofPred_eq, norm_one]
      exact ⟨(div_lt_one hM₀).mpr hM₁, hM₁⟩
    have hh := hmaps h1
    change α < ‖(ρ : ℂ)*1‖ ∧ ‖(ρ : ℂ)*1‖ < β at hh
    simpa only [mul_one] using hh
  have hbase : f (ρ : ℂ) ≠ 0 := hne _ hρmem.1 hρmem.2
  let c := (f (ρ : ℂ))⁻¹
  have hc : c ≠ 0 := inv_ne_zero hbase
  let g : ℂ → ℂ := fun z => c*f ((ρ : ℂ)*z)
  have hg : DifferentiableOn ℂ g {z | 1/M < ‖z‖ ∧ ‖z‖ < M} :=
    (differentiable_const c).differentiableOn.mul
      (hf.comp ((differentiable_const (ρ : ℂ)).mul differentiable_id).differentiableOn hmaps)
  have hgi : InjOn g {z | 1/M < ‖z‖ ∧ ‖z‖ < M} := by
    intro z hz w hw he
    exact mul_left_cancel₀ hρC (hi (hmaps hz) (hmaps hw) (mul_left_cancel₀ hc he))
  have hgne : ∀ z, 1/M < ‖z‖ → ‖z‖ < M → g z ≠ 0 := by
    intro z hz hz'
    exact mul_ne_zero hc (hne _ (hmaps ⟨hz,hz'⟩).1 (hmaps ⟨hz,hz'⟩).2)
  have hg1 : g 1 = 1 := by dsimp [g,c]; rw [mul_one, inv_mul_cancel₀ hbase]
  have hgimage : g '' sphere (0 : ℂ) 1 =
      (fun z => c*z) '' (f '' sphere (0 : ℂ) ρ) := by
    rw [← image_mul_positive_unit_sphere ρ hρ, image_image, image_image]
  have hgsep : (0 : ℂ) ∈ TauCeti.filledHull (g '' sphere (0 : ℂ) 1) := by
    rw [hgimage]
    exact (zero_mem_filledHull_image_mul_iff _ c hc).mpr hsep
  have hbound := hcollar g hg hgi hgne hg1 hgsep
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (image_mul_positive_unit_sphere ρ hρ).symm ▸ hz
  have hb := hbound w hw
  dsimp only [g,c] at hb
  rw [norm_mul, norm_inv] at hb
  have hbasepos : 0 < ‖f (ρ : ℂ)‖ := norm_pos_iff.mpr hbase
  constructor
  · have hh := mul_lt_mul_of_pos_left hb.1 hbasepos
    simpa only [← mul_assoc, mul_inv_cancel₀ hbasepos.ne', one_mul, mul_one_div] using hh
  · have hh := mul_lt_mul_of_pos_left hb.2 hbasepos
    simpa only [← mul_assoc, mul_inv_cancel₀ hbasepos.ne', one_mul, mul_comm, mul_one] using hh

end MCWDClassification

