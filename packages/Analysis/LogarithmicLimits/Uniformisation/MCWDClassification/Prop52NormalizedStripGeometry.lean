module
public import MCWDClassification.Prop52TwoEndpointStripAction
public import MCWDClassification.Prop52AffineStripNormalization

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The explicit normalised strip formula is a full conformal coordinate:
it is analytic and injective, fixes0, and maps onto exactly a strip(-1,h). -/
theorem prop52_normalized_strip_geometry (a : Circle) (x : ℝ) :
    let f : ℂ → ℂ := fun z => (boundaryStrip a x z - boundaryStrip a x 0) /
      ((boundaryStrip a x 0).im : ℂ)
    AnalyticOnNhd ℂ f (ball 0 1) ∧ InjOn f (ball 0 1) ∧ f 0 = 0 ∧
      ∃ height : ℝ, 0 < height ∧ f '' ball (0 : ℂ) 1 =
        {w : ℂ | -1 < w.im ∧ w.im < height} := by
  let φ := boundaryStrip a x
  have hφ := analyticOnNhd_boundaryStrip a x
  have h0 : φ 0 ∈ translationStrip Real.pi := boundaryStrip_mapsTo a x (by simp)
  have hb : 0 < (φ 0).im := h0.1
  have hd : ((φ 0).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hφimage : φ '' ball (0 : ℂ) 1 = translationStrip Real.pi := by
    apply Subset.antisymm (boundaryStrip_mapsTo a x).image_subset
    intro w hw
    exact ⟨boundaryStripInv a x w, boundaryStripInv_mapsTo a x hw,
      boundaryStrip_boundaryStripInv a x hw⟩
  let f : ℂ → ℂ := fun z => (φ z - φ 0) / ((φ 0).im : ℂ)
  have hfi : InjOn f (ball (0 : ℂ) 1) := by
    intro z hz w hw heq
    have he := congrArg (fun v : ℂ => v * ((φ 0).im : ℂ) + φ 0) heq
    have hraw : φ z = φ w := by
      simpa only [f, div_mul_cancel₀ _ hd, sub_add_cancel] using he
    have hi := congrArg (boundaryStripInv a x) hraw
    simpa only [φ, boundaryStripInv_boundaryStrip a x hz,
      boundaryStripInv_boundaryStrip a x hw] using hi
  have hnormal : f = fun z => (φ z - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ) := by
    funext z
    simp only [f, div_eq_mul_inv, Complex.ofReal_inv]
  have hheight : 0 < Real.pi / (φ 0).im - 1 := by
    have hdiv : 1 < Real.pi / (φ 0).im := (lt_div_iff₀ hb).mpr (by simpa using h0.2)
    linarith
  refine ⟨?_, hfi, by simp, Real.pi / (φ 0).im - 1, hheight, ?_⟩
  · intro z hz
    exact ((hφ z hz).sub analyticAt_const).div analyticAt_const hd
  · change f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < Real.pi / (φ 0).im - 1}
    rw [hnormal]
    change ((fun w : ℂ => (w - φ 0) * ((((φ 0).im)⁻¹ : ℝ) : ℂ)) ∘ φ) '' ball 0 1 = _
    rw [image_comp, hφimage]
    exact prop52_affine_normalization_strip_image (φ 0) Real.pi h0

/-- For the same actual deck generator and the same two endpoints, the
full normalised strip coordinate has a nonzero real translation period. -/
theorem prop52_normalized_strip_deck_translation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hne : γ ≠ 1)
    (a b : Circle) (hab : a ≠ b)
    (ha : discAutClosedMap γ.val ⟨a, by simp⟩ = (a : ℂ))
    (hb : discAutClosedMap γ.val ⟨b, by simp⟩ = (b : ℂ)) :
    let x := (boundaryCayley a (b : ℂ)).re
    let f : ℂ → ℂ := fun z => (boundaryStrip a x z - boundaryStrip a x 0) /
      ((boundaryStrip a x 0).im : ℂ)
    ∃ t : ℝ, t ≠ 0 ∧ ∀ z : unitDisc, f (γ.val.val z) = f z + (t : ℂ) := by
  let x := (boundaryCayley a (b : ℂ)).re
  let φ := boundaryStrip a x
  obtain ⟨s, hs⟩ := prop52_strip_translation_of_two_fixed_endpoints γ.val a b hab ha hb
  change ∀ z : unitDisc, φ (γ.val.val z) = φ z + (s : ℂ) at hs
  have hpos : 0 < (φ 0).im :=
    (boundaryStrip_mapsTo a x (show (0 : ℂ) ∈ ball 0 1 by simp)).1
  have hsne : s ≠ 0 := by
    intro hzero
    have heq : φ (γ.val.val discZero) = φ discZero := by
      simpa only [hzero, Complex.ofReal_zero, add_zero] using hs discZero
    have hinv := congrArg (boundaryStripInv a x) heq
    have hz : γ.val.val discZero = discZero := by
      apply Subtype.ext
      simpa only [φ, boundaryStripInv_boundaryStrip a x (γ.val.val discZero).property,
        boundaryStripInv_boundaryStrip a x discZero.property] using hinv
    exact discDeckGroup_fixed_point_free p γ hne discZero hz
  refine ⟨s / (φ 0).im, div_ne_zero hsne hpos.ne', ?_⟩
  intro z
  change (φ (γ.val.val z) - φ 0) / ((φ 0).im : ℂ) =
    (φ z - φ 0) / ((φ 0).im : ℂ) + ((s / (φ 0).im : ℝ) : ℂ)
  rw [hs z]
  push_cast
  ring

end MCWDClassification
