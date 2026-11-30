module
public import MCWDClassification.Prop52CyclicDeckCoordinates
public import MCWDClassification.Prop52AffineStripNormalization
public import BoundedWanderingDomains.Surfaces.UniformDiscAvoidance

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
set_option backward.isDefEq.respectTransparency false

/-- An actual nonidentity deck transformation has a conformal full-disc
coordinate with base value zero and lower imaginary boundary -1, together
with its nonzero real translation parameter. Its full image is the actual
normalised strip or half-plane, not an assumed model domain. -/
theorem prop52_exists_normalized_deck_coordinate
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hne : γ ≠ 1) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ((f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
        ∃ height : ℝ, 0 < height ∧ f '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
      ∃ t : ℝ, t ≠ 0 ∧ ∀ a : unitDisc, f (γ.val.val a : ℂ) = f a + (t : ℂ) := by
  obtain ⟨Ω, hΩ, hmodel⟩ : ∃ Ω : Set ℂ,
      (Ω = translationHalfPlane ∨ Ω = translationStrip Real.pi) ∧
      HasConformalTranslationCoordinates (Subgroup.zpowers γ.val) Ω := by
    rcases prop52_cyclic_deck_translation_coordinate_models p γ hne with h | h
    · exact ⟨translationHalfPlane, Or.inl rfl, h⟩
    · exact ⟨translationStrip Real.pi, Or.inr rfl, h⟩
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, htrans⟩ := hmodel
  have h0 : φ 0 ∈ Ω := hmφ (by simp)
  have hb : 0 < (φ 0).im := by
    rcases hΩ with heq | heq
    · rw [heq] at h0
      exact h0
    · rw [heq] at h0
      exact h0.1
  have hφi : InjOn φ (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have h := congrArg ψ hab
    simpa only [hl a ha, hl b hb] using h
  have hφimage : φ '' ball (0 : ℂ) 1 = Ω := by
    apply Subset.antisymm hmφ.image_subset
    intro w hw
    exact ⟨ψ w, hmψ hw, hr w hw⟩
  let f : ℂ → ℂ := fun a => (φ a - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ)
  have hfi : InjOn f (ball (0 : ℂ) 1) := by
    intro a ha b hb' hab
    apply hφi ha hb'
    have hd := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hb.ne')) hab
    have he := congrArg (fun w : ℂ => w + φ 0) hd
    simpa only [sub_add_cancel] using he
  have hfiΩ : f '' ball (0 : ℂ) 1 =
      (fun w : ℂ => (w - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ)) '' Ω := by
    change ((fun w : ℂ => (w - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ)) ∘ φ) '' ball 0 1 = _
    rw [image_comp, hφimage]
  refine ⟨f, ?_, hfi, by simp only [f, sub_self, zero_mul], ?_, ?_⟩
  · intro a ha
    exact ((hφ a ha).sub analyticAt_const).mul analyticAt_const
  · rcases hΩ with heq | heq
    · left
      rw [hfiΩ, heq]
      exact prop52_affine_normalization_halfPlane_image (φ 0) (heq ▸ h0)
    · right
      have h0strip : φ 0 ∈ translationStrip Real.pi := heq ▸ h0
      have hheight : 0 < Real.pi / (φ 0).im - 1 := by
        have hdiv : 1 < Real.pi / (φ 0).im := (lt_div_iff₀ hb).mpr (by simpa using h0strip.2)
        linarith
      refine ⟨Real.pi / (φ 0).im - 1, hheight, ?_⟩
      rw [hfiΩ, heq]
      exact prop52_affine_normalization_strip_image (φ 0) Real.pi h0strip
  · let e : Subgroup.zpowers γ.val := ⟨γ.val, Subgroup.mem_zpowers γ.val⟩
    obtain ⟨s, hs⟩ := htrans e
    have hs' : ∀ a : unitDisc, φ (γ.val.val a : ℂ) = φ a + (s : ℂ) := hs
    have hsne : s ≠ 0 := by
      intro he
      have hγ0 : φ (γ.val.val discZero : ℂ) = φ (discZero : ℂ) := by
        simpa only [he, Complex.ofReal_zero, add_zero] using hs' discZero
      have heq := hφi (γ.val.val discZero).property discZero.property hγ0
      exact discDeckGroup_fixed_point_free p γ hne discZero (Subtype.ext heq)
    refine ⟨s / (φ 0).im, div_ne_zero hsne hb.ne', ?_⟩
    intro a
    change (φ (γ.val.val a : ℂ) - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ) =
      (φ a - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ) + ((s / (φ 0).im : ℝ) : ℂ)
    rw [hs' a]
    simp only [div_eq_mul_inv, Complex.ofReal_mul]
    ring

end MCWDClassification