module
public import MCWDClassification.Prop52UniformAnnularCollar

/-! The universal collar estimate for the actual full unit circle. -/
@[expose] public section
open Set Filter Metric Function Complex Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- One universal collar radius controls the full unit-circle image of
every normalized univalent nonvanishing annular embedding separating zero.
The constants do not depend on the map or on a selected sequence. -/
theorem exists_uniform_annular_unit_circle_collar :
    ∃ M : ℝ, 4 < M ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      InjOn f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      (∀ z, 1/M < ‖z‖ → ‖z‖ < M → f z ≠ 0) → f 1 = 1 →
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) →
      ∀ z ∈ sphere (0 : ℂ) 1, (1 : ℝ)/2 < ‖f z‖ ∧ ‖f z‖ < 2 := by
  let K : Set ({0}ᶜ : Set ℂ) := {z | ‖(z : ℂ)‖ = 1}
  have hImage : (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) '' K = sphere (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖(z : ℂ)‖ = 1 at hz
      simpa only [mem_sphere, dist_zero_right] using hz
    · intro hw
      have hnorm : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
      have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
      exact ⟨⟨w, hw₀⟩, hnorm, rfl⟩
  have hK : IsCompact K := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [hImage]
    exact isCompact_sphere _ _)
  have hKne : K.Nonempty := ⟨⟨1, by simp⟩, by simp [K]⟩
  obtain ⟨M, hM, hcollar⟩ := exists_uniform_annular_collar_for_marked_compact
    K hK hKne (fun _ hz => hz)
  refine ⟨M, hM, ?_⟩
  intro f hf hi hne hnorm hsep z hz
  have himage : ((fun z : ({0}ᶜ : Set ℂ) => f z) '' K) =
      f '' sphere (0 : ℂ) 1 := by
    rw [← hImage, image_image]
  have hsepK : (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f z) '' K) :=
    himage.symm ▸ hsep
  have hzN : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hzN]; norm_num)
  exact hcollar f hf hi hne hnorm hsepK ⟨z, hz₀⟩ hzN

end MCWDClassification

