module
public import MCWDClassification.LiftedLeafStabilizerNontrivial
public import MCWDClassification.TranslationParameters

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- The shift is evaluated at a point of the invariant lifted region. -/
def regionTranslationParameter (p : DiscCover M) (V : Set unitDisc)
    (q : unitDisc → ℂ) (a : unitDisc) (γ : discRegionStabilizer p V) : ℝ :=
  (q (γ.val.val.val a) - q a).re

/-- A genuine translation law on the region is recovered from evaluation
at any one point of that region. -/
theorem regionTranslationParameter_spec
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V) (γ : discRegionStabilizer p V)
    (ht : ∃ t : ℝ, ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    ∀ x ∈ V, q (γ.val.val.val x) = q x + (regionTranslationParameter p V q a γ : ℂ) := by
  obtain ⟨t, ht⟩ := ht
  have hp : regionTranslationParameter p V q a γ = t := by
    unfold regionTranslationParameter
    rw [ht a ha]
    simp
  rw [hp]
  exact ht

/-- The local translation parameters form a homomorphism on the actual
region stabilizer. No translation action outside the region is assumed. -/
def regionTranslationParameterHom
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V)
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    discRegionStabilizer p V →* Multiplicative ℝ where
  toFun γ := Multiplicative.ofAdd (regionTranslationParameter p V q a γ)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change regionTranslationParameter p V q a 1 = 0
    simp [regionTranslationParameter]
  map_mul' γ δ := by
    apply Multiplicative.toAdd.injective
    change regionTranslationParameter p V q a (γ * δ) =
      regionTranslationParameter p V q a γ + regionTranslationParameter p V q a δ
    have hdmem : δ.val.val.val a ∈ V :=
      (show δ.val.val.val '' V = V from δ.property).subset
        (mem_image_of_mem δ.val.val.val ha)
    have hg := regionTranslationParameter_spec p V q a ha γ (ht γ) _ hdmem
    have hd := regionTranslationParameter_spec p V q a ha δ (ht δ) a ha
    unfold regionTranslationParameter
    change (q (γ.val.val.val (δ.val.val.val a)) - q a).re = _
    rw [hg, hd]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    unfold regionTranslationParameter
    simp only [Complex.sub_re]
    ring

/-- Coordinate injectivity on the region makes the stabilizer's parameter
homomorphism faithful, by uniqueness of a deck map from one-point evaluation. -/
theorem regionTranslationParameterHom_injective
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V) (hq : InjOn q V)
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    Injective (regionTranslationParameterHom p V q a ha ht) := by
  intro γ δ he
  have hp : regionTranslationParameter p V q a γ = regionTranslationParameter p V q a δ :=
    congrArg Multiplicative.toAdd he
  apply Subtype.ext
  apply discDeckGroup_eval_injective p a
  apply hq
  · exact (show γ.val.val.val '' V = V from γ.property).subset
      (mem_image_of_mem γ.val.val.val ha)
  · exact (show δ.val.val.val '' V = V from δ.property).subset
      (mem_image_of_mem δ.val.val.val ha)
  · rw [regionTranslationParameter_spec p V q a ha γ (ht γ) a ha,
      regionTranslationParameter_spec p V q a ha δ (ht δ) a ha, hp]

/-- Faithful translation action on a lifted region forces its deck
stabilizer to be commutative. -/
theorem region_stabilizer_commute_of_translation_coordinate
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V) (hq : InjOn q V)
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ))
    (γ δ : discRegionStabilizer p V) : Commute γ δ := by
  apply regionTranslationParameterHom_injective p V q a ha hq ht
  simp only [map_mul, mul_comm]

end MCWDClassification
