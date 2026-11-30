module
public import MCWDClassification.TranslationModels

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A translation parameter is recovered by evaluating at the origin. -/
def translationParameter (φ : ℂ → ℂ) (γ : DiscAut) : ℝ :=
  (φ (γ.val discZero : ℂ) - φ (discZero : ℂ)).re

theorem translationParameter_spec (φ : ℂ → ℂ) (γ : DiscAut)
    (h : ∃ t : ℝ, ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) :
    ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (translationParameter φ γ : ℂ) := by
  obtain ⟨t, ht⟩ := h
  have hp : translationParameter φ γ = t := by
    unfold translationParameter
    rw [ht discZero]
    simp
  rw [hp]
  exact ht

/-- Addition of real translation parameters is the disc-automorphism group law. -/
def translationParameterHom (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) : H →* Multiplicative ℝ where
  toFun γ := Multiplicative.ofAdd (translationParameter φ γ.val)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change translationParameter φ 1 = 0
    simp [translationParameter]
  map_mul' γ δ := by
    apply Multiplicative.toAdd.injective
    change translationParameter φ (γ.val * δ.val) =
      translationParameter φ γ.val + translationParameter φ δ.val
    have hg := translationParameter_spec φ γ.val (ht γ.val γ.property) (δ.val.val discZero)
    have hd := translationParameter_spec φ δ.val (ht δ.val δ.property) discZero
    unfold translationParameter
    change (φ (γ.val.val (δ.val.val discZero) : ℂ) - φ (discZero : ℂ)).re = _
    rw [hg, hd]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    unfold translationParameter
    simp only [Complex.sub_re]
    ring

/-- Injectivity of the conjugating coordinate makes the parameter faithful. -/
theorem translationParameterHom_injective (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (hinj : Set.InjOn φ (ball (0 : ℂ) 1))
    (ht : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) :
    Function.Injective (translationParameterHom H φ ht) := by
  intro γ δ he
  have hp : translationParameter φ γ.val = translationParameter φ δ.val :=
    congrArg Multiplicative.toAdd he
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  apply hinj (γ.val.val z).property (δ.val.val z).property
  rw [translationParameter_spec φ γ.val (ht γ.val γ.property) z,
    translationParameter_spec φ δ.val (ht δ.val δ.property) z, hp]

/-- A conjugacy to the full translation group supplies the group isomorphism
used at source line 796. Topological compatibility is a separate obligation. -/
theorem translation_group_mulEquiv (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (h : ConformallyConjugateToTranslations H Ω) :
    Nonempty (H ≃* Multiplicative ℝ) := by
  obtain ⟨φ, ψ, _, _, _, _, hleft, _, ht, hfull⟩ := h
  have hinj : Set.InjOn φ (ball (0 : ℂ) 1) := by
    intro x hx y hy he
    exact (hleft x hx).symm.trans ((congrArg ψ he).trans (hleft y hy))
  refine ⟨MulEquiv.ofBijective (translationParameterHom H φ ht) ⟨
    translationParameterHom_injective H φ hinj ht, ?_⟩⟩
  intro t
  obtain ⟨γ, hγ, hparam⟩ := hfull (Multiplicative.toAdd t)
  refine ⟨⟨γ, hγ⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change translationParameter φ γ = Multiplicative.toAdd t
  unfold translationParameter
  rw [hparam discZero]
  simp

end MCWDClassification
