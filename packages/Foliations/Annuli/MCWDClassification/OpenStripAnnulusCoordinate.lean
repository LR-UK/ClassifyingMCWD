module
public import MCWDClassification.OpenDomainTranslationQuotient

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The horizontal strip with its inherited complex-manifold structure. -/
def openTranslationStrip (height : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨translationStrip height,
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)⟩

/-- A holomorphic strip covering with the translation-period fibres gives
an actual conformal annulus coordinate and its height/period modulus.
This formulation applies to the band covering rather than requiring a
covering of the entire ambient Riemann surface. -/
theorem open_strip_quotient_coordinate_and_modulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (height : ℝ) (hh : 0 < height)
    (p : C(openTranslationStrip height, M))
    (hp : IsQuotientMap p) (hl : IsLocalHomeomorph p)
    (hhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    (t : ℝ) (ht : 0 < t)
    (hperiod : ∀ a b : openTranslationStrip height, p a = p b ↔
      ∃ n : ℤ, (b : ℂ) = (a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph M ℂ),
      0 < r ∧ r < 1 ∧ e.source = univ ∧
      e.target = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      (∀ a : openTranslationStrip height, e (p a) = translationExp t a) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      roundAnnulusModulus r 1 = height / t := by
  have hne : ((openTranslationStrip height : TopologicalSpace.Opens ℂ) : Set ℂ).Nonempty := by
    refine ⟨⟨0, height / 2⟩, ?_⟩
    change 0 < height / 2 ∧ height / 2 < height
    constructor <;> linarith
  obtain ⟨e, hes, het, heq, he, hei⟩ :=
    open_domain_translation_quotient_coordinate (openTranslationStrip height) _ hne
      p hp hl hhp t (ne_of_gt ht) (translationExp_image_strip t ht height) hperiod
  refine ⟨Real.exp (-(2 * Real.pi / t) * height), e, Real.exp_pos _, ?_,
    hes, het, heq, he, hei, roundAnnulusModulus_strip_radius height t (ne_of_gt ht)⟩
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos
    (neg_neg_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) ht)) hh

end MCWDClassification
