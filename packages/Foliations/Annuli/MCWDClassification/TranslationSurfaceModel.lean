module
public import MCWDClassification.QuotientCoordinateDescent
public import MCWDClassification.ExponentialDomainQuotient
public import MCWDClassification.DeckOrbitQuotient

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Descend the exponential coordinate to the actual surface using equality
of its fibres with the deck-period relation. The conclusion includes the
commuting identity, not just an abstract homeomorphism of types. -/
theorem surface_homeomorph_of_translation_period
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (Ω A : Set ℂ) (hΩ : IsOpen Ω)
    (E : unitDisc ≃ₜ Ω) (t : ℝ) (ht : t ≠ 0)
    (him : translationExp t '' Ω = A)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ Q : M ≃ₜ A, ∀ z : unitDisc, (Q (p.projection z) : ℂ) = translationExp t (E z) := by
  obtain ⟨g, hg, hquot⟩ := translationExp_domain_isQuotientMap t ht Ω A hΩ him
  let f : C(unitDisc, M) := ⟨p.projection, p.holomorphic.continuous⟩
  let G : C(unitDisc, A) := g.comp ⟨E, E.continuous⟩
  have hG : IsQuotientMap G := hquot.comp E.isQuotientMap
  have hrel (a b : unitDisc) : f a = f b ↔ G a = G b := by
    change p.projection a = p.projection b ↔ g (E a) = g (E b)
    rw [Subtype.ext_iff, hg (E a), hg (E b)]
    rw [eq_comm (a := translationExp t (E a)), translationExp_eq_iff t ht]
    exact hperiod a b
  obtain ⟨Q, hQ⟩ := exists_homeomorph_of_quotientMaps_same_fibres f G
    (discCover_isQuotientMap p) hG hrel
  refine ⟨Q, fun z => ?_⟩
  have h := congrArg (fun w : A => (w : ℂ)) (hQ z)
  exact h.trans (hg (E z))

/-- The half-plane translation model descends to a punctured unit disc. -/
theorem surface_homeomorph_puncturedDisc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (E : unitDisc ≃ₜ translationHalfPlane) (t : ℝ) (ht : 0 < t)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    Nonempty (M ≃ₜ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < 1}) := by
  have hopen : IsOpen translationHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨Q, _⟩ := surface_homeomorph_of_translation_period p translationHalfPlane _
    hopen E t (ne_of_gt ht) (translationExp_image_halfPlane t ht) hperiod
  exact ⟨Q⟩

/-- The positive-height strip model descends to a round annulus with positive
inner radius strictly less than one. -/
theorem surface_homeomorph_roundAnnulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (height : ℝ) (hh : 0 < height)
    (E : unitDisc ≃ₜ translationStrip height) (t : ℝ) (ht : 0 < t)
    (hperiod : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, (E b : ℂ) = (E a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Nonempty (M ≃ₜ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) := by
  have hopen : IsOpen (translationStrip height) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨Q, _⟩ := surface_homeomorph_of_translation_period p (translationStrip height) _
    hopen E t (ne_of_gt ht) (translationExp_image_strip t ht height) hperiod
  refine ⟨Real.exp (-(2 * Real.pi / t) * height), Real.exp_pos _, ?_, ⟨Q⟩⟩
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) ht)) hh

end MCWDClassification
