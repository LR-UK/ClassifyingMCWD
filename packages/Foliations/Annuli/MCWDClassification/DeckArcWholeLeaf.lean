module
public import MCWDClassification.TranslatedArcCoordinateRegions
public import MCWDClassification.CyclicTranslationOrbits
public import MCWDClassification.AnnularNontriviality

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Whole-leaf bijectivity for an actual disc deck transformation and the
intertwined limit coordinate. The nonzero shift is derived from its
nonidentity image in the translation group. -/
theorem intertwined_deck_arc_whole_leaf_bijective
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (G : unitDisc → unitDisc) (hG : Continuous G)
    (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hiφ : InjOn φ (ball (0 : ℂ) 1))
    (htrans : ∀ δ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (δ.val x : ℂ) = φ (x : ℂ) + (t : ℂ))
    (Ψ : discDeckGroup p →* H)
    (hΨ : ∀ δ x, G (δ.val.val x) = (Ψ δ).val.val (G x))
    (γ : discDeckGroup p) (hne : Ψ γ ≠ 1)
    (β : C(Icc (0 : ℝ) 1, unitDisc))
    (hend : β ⟨1, by simp⟩ = γ.val.val (β ⟨0, by simp⟩))
    (c : ℂ)
    (hcoord : ∀ s, φ (G (β s) : ℂ) = c +
      ((s : ℝ) * translationParameter φ (Ψ γ).val : ℝ))
    (U : Set unitDisc) (hU : IsOpen U)
    (hi : InjOn (fun x => φ (G x : ℂ)) U)
    (hβU : ∀ s, β s ∈ U) (heβU : ∀ s, γ.val.val (β s) ∈ U) :
    BijOn (fun x => (φ (G x : ℂ)).re)
      (levelComponent (fun x => (φ (G x : ℂ)).im) (β ⟨0, by simp⟩)) univ := by
  let e : ℤ → unitDisc ≃ₜ unitDisc := fun n => (γ ^ n).val.val
  have hzero : ∀ x, e 0 x = x := by intro x; simp [e]
  have hsucc : ∀ n x, e (n + 1) x = e n (e 1 x) := by
    intro n x
    simp only [e, zpow_add, zpow_one]
    rfl
  have hshift : ∀ (n : ℤ) x, φ (G (e n x) : ℂ) = φ (G x : ℂ) +
      ((n : ℝ) * translationParameter φ (Ψ γ).val : ℝ) := by
    intro n x
    change φ (G ((γ ^ n).val.val x) : ℂ) = _
    rw [hΨ]
    have hs := translationParameter_spec φ (Ψ (γ ^ n)).val
      (htrans (Ψ (γ ^ n)).val (Ψ (γ ^ n)).property) (G x)
    rw [map_zpow, translationParameter_zpow H φ htrans] at hs
    simpa only [zsmul_eq_mul, map_zpow] using hs
  apply deck_translated_arc_whole_leaf_bijective e hzero hsucc β β.continuous
    (by simpa only [e, zpow_one] using hend) (fun x => φ (G x : ℂ))
    (hφ.comp_continuous (continuous_subtype_val.comp hG) (fun x => (G x).property))
    c (translationParameter φ (Ψ γ).val)
    (translationParameter_ne_zero H φ hiφ htrans (Ψ γ) hne) hcoord hshift U hU hi hβU
  simpa only [e, zpow_one] using heβU

end MCWDClassification
