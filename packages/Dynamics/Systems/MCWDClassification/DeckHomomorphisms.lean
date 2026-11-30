module
public import MCWDClassification.DeckTopology

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- The unique target deck transformation intertwined with a source deck
 transformation by a lifted map; the covering argument at source line 725. -/
theorem existsUnique_intertwined_deck (p : DiscCover M) (q : DiscCover N)
    (f : M → N) (g : unitDisc → unitDisc) (hg : Continuous g)
    (hfac : q.projection ∘ g = f ∘ p.projection) (γ : discDeckGroup p) :
    ∃! δ : discDeckGroup q, ∀ z, δ.val.val (g z) = g (γ.val.val z) := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  have hfacPoint (z : unitDisc) : q.projection (g z) = f (p.projection z) :=
    congrFun hfac z
  have hab : q.projection (g discZero) = q.projection (g (γ.val.val discZero)) := by
    rw [hfacPoint discZero, hfacPoint (γ.val.val discZero), γ.property discZero]
  obtain ⟨δ, hδ⟩ := exists_discDeckGroup_element q (g discZero) (g (γ.val.val discZero)) hab
  have heq : (δ.val.val : unitDisc → unitDisc) ∘ g = g ∘ γ.val.val := by
    apply q.covering.eq_of_comp_eq (δ.val.val.continuous.comp hg)
      (hg.comp γ.val.val.continuous) _ discZero hδ
    funext z
    change q.projection (δ.val.val (g z)) = q.projection (g (γ.val.val z))
    rw [δ.property, hfacPoint z, hfacPoint (γ.val.val z), γ.property z]
  refine ⟨δ, fun z => congrFun heq z, ?_⟩
  intro ε hε
  apply discDeckGroup_eval_injective q (g discZero)
  exact (hε discZero).trans (congrFun heq discZero).symm

/-- The deck-group homomorphism associated with a lifted map.
 No non-contracting hypothesis is needed for this first covering-theoretic step. -/
theorem exists_intertwining_deck_hom (p : DiscCover M) (q : DiscCover N)
    (f : M → N) (g : unitDisc → unitDisc) (hg : Continuous g)
    (hfac : q.projection ∘ g = f ∘ p.projection) :
    ∃ Φ : discDeckGroup p →* discDeckGroup q,
      ∀ γ z, (Φ γ).val.val (g z) = g (γ.val.val z) := by
  let T : discDeckGroup p → discDeckGroup q := fun γ =>
    (existsUnique_intertwined_deck p q f g hg hfac γ).choose
  have hT (γ : discDeckGroup p) (z : unitDisc) :
      (T γ).val.val (g z) = g (γ.val.val z) :=
    (existsUnique_intertwined_deck p q f g hg hfac γ).choose_spec.1 z
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := ?_ }, hT⟩
  · apply discDeckGroup_eq_one_of_fixed q (T 1) (g discZero)
    exact hT 1 discZero
  · intro γ δ
    apply discDeckGroup_eval_injective q (g discZero)
    change (T (γ * δ)).val.val (g discZero) =
      (T γ).val.val ((T δ).val.val (g discZero))
    rw [hT (γ * δ), hT δ, hT γ]
    rfl

end MCWDClassification
