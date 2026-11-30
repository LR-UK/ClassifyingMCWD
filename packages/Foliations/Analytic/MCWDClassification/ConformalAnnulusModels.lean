module
public import MCWDClassification.StripQuotientModulus
public import MCWDClassification.InfiniteCyclicDeckGroups

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- An actual conformal coordinate onto a round annulus. The radius zero
case is a punctured disc; modulus uniqueness is not part of this predicate. -/
def HasConformalRoundAnnulusModel (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    (r : ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph M ℂ, e.source = univ ∧
    e.target = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target

/-- The half-plane alternative gives a conformal punctured-disc coordinate. -/
theorem cyclic_halfPlane_conformal_puncturedDisc
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (H : ClosedSubgroup DiscAut)
    (hH : ConformallyConjugateToTranslations H translationHalfPlane)
    (hKH : discDeckGroup p ≤ H.toSubgroup) : HasConformalRoundAnnulusModel M 0 := by
  obtain ⟨E, hE, t, ht, hp⟩ :=
    exists_positive_holomorphic_cover_coordinate p H translationHalfPlane hH hKH
  have hopen : IsOpen translationHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨e, hes, het, hcomm, he, hei⟩ :=
    surface_conformal_coordinate_of_translation_period p translationHalfPlane _
      hopen E hE t (ne_of_gt ht) (translationExp_image_halfPlane t ht) hp
  exact ⟨e, hes, het, he, hei⟩

/-- Both translation alternatives give conformal, rather than merely
topological, annular models for the multiply connected covered surface. -/
theorem conformal_round_model_of_translation_limit
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M)
    (H : ClosedSubgroup DiscAut) (hKH : discDeckGroup p ≤ H.toSubgroup)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ HasConformalRoundAnnulusModel M r := by
  let : Nontrivial (discDeckGroup p) := discDeckGroup_nontrivial_of_not_simplyConnected p hnot
  rcases hmodels with hhalf | ⟨height, hh, hstrip⟩
  · let : IsCyclic (discDeckGroup p) :=
      discDeckGroup_isCyclic_of_le_translation_group p H translationHalfPlane hhalf hKH
    exact ⟨0, le_refl _, zero_lt_one, cyclic_halfPlane_conformal_puncturedDisc p H hhalf hKH⟩
  · let : IsCyclic (discDeckGroup p) :=
      discDeckGroup_isCyclic_of_le_translation_group p H (translationStrip height) hstrip hKH
    obtain ⟨t, r, e, ht, hr, hr1, hes, het, he, hei, hmod⟩ :=
      cyclic_strip_surface_coordinate_and_modulus p H height hh hstrip hKH
    exact ⟨r, hr.le, hr1, e, hes, het, he, hei⟩
end MCWDClassification
