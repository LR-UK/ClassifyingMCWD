module
public import MCWDClassification.Prop52NormalizedAnnulusImageKernel
public import MCWDClassification.Prop52FilledHullNormalization
public import MCWDClassification.Prop52ActualNormalizedCoreSeparation

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Points deep in the actual source annuli have their ENTIRE physical
circle in the actual image eventually. This follows by rescaling the proved
normal-family image kernel at those moving points, not from a radial-growth
estimate or an assumed varying-target kernel. -/
theorem prop52_eventually_full_circle_at_deep_annular_points
    (f : ℕ → ℂ → ℂ) (r R : ℕ → ℝ) (p : ℕ → ℂ)
    (hr : ∀ n, 0 < r n)
    (hp : ∀ n, r n < ‖p n‖ ∧ ‖p n‖ < R n)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (hdepth₁ : Tendsto (fun n => r n / ‖p n‖) atTop (𝓝 0))
    (hdepth₂ : Tendsto (fun n => R n / ‖p n‖) atTop atTop)
    (hsep : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull
      (f n '' sphere (0 : ℂ) ‖p n‖)) :
    ∀ᶠ n in atTop, {w : ℂ | ‖w‖ = ‖f n (p n)‖} ⊆
      f n '' {z | r n < ‖z‖ ∧ ‖z‖ < R n} := by
  have hppos (n : ℕ) : 0 < ‖p n‖ := (hr n).trans (hp n).1
  have hpne (n : ℕ) : p n ≠ 0 := norm_pos_iff.mp (hppos n)
  have hfne (n : ℕ) : f n (p n) ≠ 0 := hne n (p n) (hp n).1 (hp n).2
  let g : ℕ → ℂ → ℂ := fun n w => (f n (p n))⁻¹ * f n (p n * w)
  let low : ℕ → ℝ := fun n => r n / ‖p n‖
  let high : ℕ → ℝ := fun n => R n / ‖p n‖
  have hmap (n : ℕ) (w : ℂ) (hw : low n < ‖w‖ ∧ ‖w‖ < high n) :
      r n < ‖p n * w‖ ∧ ‖p n * w‖ < R n := by
    rw [norm_mul]
    exact ⟨by simpa only [mul_comm] using (div_lt_iff₀ (hppos n)).mp hw.1,
      by simpa only [mul_comm] using (lt_div_iff₀ (hppos n)).mp hw.2⟩
  have hg (n : ℕ) : DifferentiableOn ℂ (g n)
      {w | low n < ‖w‖ ∧ ‖w‖ < high n} := by
    have hm : Differentiable ℂ (fun w : ℂ => p n * w) :=
      (differentiable_const (p n)).mul differentiable_id
    exact (differentiable_const ((f n (p n))⁻¹)).differentiableOn.mul ((hf n).comp hm.differentiableOn (hmap n))
  have hgi (n : ℕ) : InjOn (g n) {w | low n < ‖w‖ ∧ ‖w‖ < high n} := by
    intro w hw v hv heq
    have heq' : f n (p n * w) = f n (p n * v) :=
      mul_left_cancel₀ (inv_ne_zero (hfne n)) heq
    exact mul_left_cancel₀ (hpne n) (hi n (hmap n w hw) (hmap n v hv) heq')
  have hgn (n : ℕ) (w : ℂ) (hw₁ : low n < ‖w‖) (hw₂ : ‖w‖ < high n) : g n w ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hfne n))
      (hne n (p n*w) (hmap n w ⟨hw₁, hw₂⟩).1 (hmap n w ⟨hw₁, hw₂⟩).2)
  have hg1 (n : ℕ) : g n 1 = 1 := by
    dsimp only [g]
    rw [mul_one, inv_mul_cancel₀ (hfne n)]
  have hgsep : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull (g n '' sphere (0 : ℂ) 1) := by
    filter_upwards [hsep] with n hn
    have him : g n '' sphere (0 : ℂ) 1 =
        (fun v : ℂ => (f n (p n))⁻¹ * v) '' (f n '' sphere (0 : ℂ) ‖p n‖) := by
      rw [← prop52_mul_unit_sphere_image (p n) (hpne n), image_image, image_image]
    rw [him]
    exact (zero_mem_filledHull_image_mul_iff _ _ (inv_ne_zero (hfne n))).mpr hn
  have hlow (n : ℕ) : 0 < low n ∧ low n < 1 :=
    ⟨div_pos (hr n) (hppos n), (div_lt_one (hppos n)).mpr (hp n).1⟩
  have hhigh (n : ℕ) : 1 < high n := (one_lt_div (hppos n)).mpr (hp n).2
  have hkernel := prop52_normalized_annulus_compact_image_kernel g low high hlow hhigh
    hdepth₁ hdepth₂ hg hgi hgn hg1 hgsep (sphere (0 : ℂ) 1) (isCompact_sphere _ _)
    (by intro w hw; exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; norm_num))
  filter_upwards [hkernel] with n hn
  intro w hw
  have hc : ‖(f n (p n))⁻¹ * w‖ = 1 := by
    rw [norm_mul, norm_inv, hw, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hfne n))]
  obtain ⟨v, hv, hgv⟩ := hn (mem_sphere_zero_iff_norm.mpr hc)
  refine ⟨p n * v, hmap n v hv, ?_⟩
  change (f n (p n))⁻¹ * f n (p n*v) = (f n (p n))⁻¹ * w at hgv
  exact mul_left_cancel₀ (inv_ne_zero (hfne n)) hgv
end MCWDClassification


