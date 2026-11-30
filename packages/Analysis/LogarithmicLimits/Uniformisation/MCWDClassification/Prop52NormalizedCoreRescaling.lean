module
public import MCWDClassification.Prop52ScaledAnnularCircleCollar

/-! Retain the actual normalization data needed to apply either uniform
collar or nonzero-winding theorem to a chosen core circle. -/
@[expose] public section
open Set Metric Complex
noncomputable section
namespace MCWDClassification

/-- Source rescaling and division by the marked value preserve all actual
holomorphic/univalent/nonvanishing/separation data. -/
theorem normalized_core_rescaling_data
    (M : ℝ) (hM : 1 < M) (f : ℂ → ℂ) (α β ρ : ℝ)
    (hρ : 0 < ρ) (hα : α < ρ/M) (hβ : ρ*M < β)
    (hf : DifferentiableOn ℂ f {z | α < ‖z‖ ∧ ‖z‖ < β})
    (hi : InjOn f {z | α < ‖z‖ ∧ ‖z‖ < β})
    (hne : ∀ z, α < ‖z‖ → ‖z‖ < β → f z ≠ 0)
    (hsep : (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) ρ)) :
    let g : ℂ → ℂ := fun z => (f (ρ : ℂ))⁻¹*f ((ρ : ℂ)*z)
    DifferentiableOn ℂ g {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
      InjOn g {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
      (∀ z, 1/M < ‖z‖ → ‖z‖ < M → g z ≠ 0) ∧ g 1 = 1 ∧
      (0 : ℂ) ∈ TauCeti.filledHull (g '' sphere (0 : ℂ) 1) := by
  have hM₀ : 0 < M := zero_lt_one.trans hM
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
      simp only [mem_ofPred_eq,norm_one]
      exact ⟨(div_lt_one hM₀).mpr hM, hM⟩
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
  exact ⟨hg,hgi,hgne,hg1,hgsep⟩

end MCWDClassification

