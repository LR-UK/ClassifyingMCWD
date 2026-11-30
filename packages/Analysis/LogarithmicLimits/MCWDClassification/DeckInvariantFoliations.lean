module
public import MCWDClassification.DiscCoordinateFoliations

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The two pullback foliations of the limit map and their deck invariance,
from the translation coordinate and the equivariance already proved for G.
This is the upstairs part of the manuscript's foliation construction. -/
theorem exists_deck_invariant_coordinate_foliations
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃ C L : SingularAnalyticFoliation unitDisc,
      (∀ x, C.leaf x = levelComponent (fun y => (φ (G y)).im) x) ∧
      (∀ x, L.leaf x = levelComponent (fun y => (φ (G y)).re) x) ∧
      ∀ (γ : discDeckGroup p) x,
        γ.val.val '' C.leaf x = C.leaf (γ.val.val x) ∧
        γ.val.val '' L.leaf x = L.leaf (γ.val.val x) := by
  obtain ⟨C, L, hC, hL⟩ := exists_disc_coordinate_foliations (φ ∘ G)
    (hφhol.comp hGhol) (coordinate_comp_nonconstant φ hφinj G hGn)
  refine ⟨C, L, hC, hL, ?_⟩
  intro γ x
  obtain ⟨t, ht⟩ := hφ (Ψ γ)
  have he : ∀ y, (φ ∘ G) (γ.val.val y) = (φ ∘ G) y + (t : ℂ) := by
    intro y
    dsimp only [comp_apply]
    rw [hG γ y, ht (G y)]
  simpa only [hC, hL, comp_apply] using
    image_coordinate_leaves_of_translation (φ ∘ G) γ.val.val t he x

/-- Images of deck-invariant leaves do not depend on the chosen lift of
an underlying point. This uses deck transitivity of the universal covering. -/
theorem projected_leaf_eq_of_same_cover_point
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (C : SingularAnalyticFoliation unitDisc)
    (hi : ∀ (γ : discDeckGroup p) x,
      γ.val.val '' C.leaf x = C.leaf (γ.val.val x))
    (a b : unitDisc) (hab : p.projection a = p.projection b) :
    p.projection '' C.leaf a = p.projection '' C.leaf b := by
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p a b hab
  rw [← hγ, ← hi γ a, image_image]
  congr 1
  funext x
  exact (γ.property x).symm

/-- The projected leaf is connected, as the continuous image of its
upstairs leaf. The analytic local-model descent is a separate obligation. -/
theorem isConnected_projected_leaf
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (C : SingularAnalyticFoliation unitDisc) (a : unitDisc) :
    IsConnected (p.projection '' C.leaf a) :=
  (C.connected a).image p.projection p.holomorphic.continuous.continuousOn

/-- If a projected leaf contains a projected point, it is also the
projected leaf based at any lift of that point. Thus deck-invariant leaves
project to a partition, rather than merely a family of connected sets. -/
theorem projected_leaf_eq_of_mem
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (C : SingularAnalyticFoliation unitDisc)
    (hi : ∀ (γ : discDeckGroup p) x,
      γ.val.val '' C.leaf x = C.leaf (γ.val.val x))
    (a b : unitDisc) (hb : p.projection b ∈ p.projection '' C.leaf a) :
    p.projection '' C.leaf a = p.projection '' C.leaf b := by
  obtain ⟨c, hc, hcb⟩ := hb
  rw [C.leaf_eq a c hc]
  exact projected_leaf_eq_of_same_cover_point p C hi c b hcb
end MCWDClassification
