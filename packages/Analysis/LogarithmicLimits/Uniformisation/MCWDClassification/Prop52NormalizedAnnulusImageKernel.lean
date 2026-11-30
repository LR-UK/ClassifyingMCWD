module
public import MCWDClassification.Prop52ExpandingImageKernel
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open Set Filter Function Metric Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The actual annular image kernel, requiring only the two source radii
and the central circle condition. The auxiliary extraction annuli are derived
by square roots of those radii. -/
theorem prop52_normalized_annulus_compact_image_kernel
    (f : ℕ → ℂ → ℂ) (r R : ℕ → ℝ)
    (hr : ∀ n, 0 < r n ∧ r n < 1) (hR : ∀ n, 1 < R n)
    (hrt : Tendsto r atTop (𝓝 0)) (hRt : Tendsto R atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (hnorm : ∀ n, f n 1 = 1)
    (hsep : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull (f n '' sphere (0 : ℂ) 1))
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ({0}ᶜ : Set ℂ)) :
    ∀ᶠ n in atTop, K ⊆ f n '' {z : ℂ | r n < ‖z‖ ∧ ‖z‖ < R n} := by
  let J : Set ({0}ᶜ : Set ℂ) := {z | ‖(z : ℂ)‖ = 1}
  have hImage : (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) '' J = sphere (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr hz
    · intro hw
      have hn := mem_sphere_zero_iff_norm.mp hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
      exact ⟨⟨w, hw0⟩, hn, rfl⟩
  have hJ : IsCompact J := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    (by rw [hImage]; exact isCompact_sphere _ _)
  have hJne : J.Nonempty := ⟨⟨1, by simp⟩, by simp [J]⟩
  have hsepJ : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull
      ((fun z : ({0}ᶜ : Set ℂ) => f n z) '' J) := by
    simpa only [← hImage, image_image] using hsep
  apply prop52_compact_image_kernel_expanding_annuli f r
    (fun n => Real.sqrt (r n)) (fun n => Real.sqrt (R n)) R
    (fun n => Real.lt_sqrt_self_iff.mpr ⟨(hr n).1.ne', (hr n).2⟩)
    (fun n => Real.sqrt_pos.mpr (hr n).1)
    (fun n => (Real.sqrt_le_one.mpr (hr n).2.le).trans
      (Real.one_le_sqrt.mpr (hR n).le))
    (fun n => Real.sqrt_lt_self_iff.mpr (hR n))
    (by simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hrt)
    (Real.tendsto_sqrt_atTop.comp hRt) hf hi hne hnorm J hJ hJne hsepJ K hK hKU
end MCWDClassification

