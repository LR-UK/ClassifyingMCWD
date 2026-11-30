module
public import MCWDClassification.LimitMapFoliationDescent

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The already chosen downstairs coordinate foliations have upstairs
analytic foliations with exact deck invariance and projection formulas. -/
theorem exists_upstairs_foliations_for_projected_coordinates
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (D E : SingularAnalyticFoliation M)
    (hD : ∀ a, D.leaf (p.projection a) =
      p.projection '' levelComponent (fun b => (φ (G b)).im) a)
    (hE : ∀ a, E.leaf (p.projection a) =
      p.projection '' levelComponent (fun b => (φ (G b)).re) a) :
    ∃ C L : SingularAnalyticFoliation unitDisc,
      (∀ a, C.leaf a = levelComponent (fun b => (φ (G b)).im) a) ∧
      (∀ a, L.leaf a = levelComponent (fun b => (φ (G b)).re) a) ∧
      (∀ (γ : discDeckGroup p) a,
        γ.val.val '' C.leaf a = C.leaf (γ.val.val a) ∧
        γ.val.val '' L.leaf a = L.leaf (γ.val.val a)) ∧
      (∀ a, D.leaf (p.projection a) = p.projection '' C.leaf a) ∧
      (∀ a, E.leaf (p.projection a) = p.projection '' L.leaf a) := by
  obtain ⟨C, L, hC, hL, hi⟩ := exists_deck_invariant_coordinate_foliations
    p H φ G hφhol hφinj hGhol hGn Ψ hG hφ
  exact ⟨C, L, hC, hL, hi,
    (fun a => by rw [hC]; exact hD a),
    (fun a => by rw [hL]; exact hE a)⟩

end MCWDClassification
