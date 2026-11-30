module
public import MCWDClassification.DeckHomomorphisms
public import MCWDClassification.DiscreteTranslationGroups

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- An injective disc lift makes its intertwined deck homomorphism injective. -/
theorem intertwined_deck_hom_injective
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N) (g : unitDisc → unitDisc) (hg : Injective g)
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ z, (Φ γ).val.val (g z) = g (γ.val.val z)) : Injective Φ := by
  intro γ δ he
  apply discDeckGroup_eval_injective p discZero
  apply hg
  rw [← hΦ γ discZero, ← hΦ δ discZero, he]

/-- A faithful homomorphism from a nontrivial group has nontrivial image. -/
theorem hom_range_ne_bot_of_injective {G J : Type*} [Group G] [Group J]
    [Nontrivial G] (Φ : G →* J) (hΦ : Injective Φ) : Φ.range ≠ ⊥ := by
  intro he
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hm : Φ g ∈ Φ.range := ⟨g, rfl⟩
  rw [he, Subgroup.mem_bot] at hm
  apply hg
  apply hΦ
  simpa using hm

/-- The finite-index inference used at source line 798, with an actual image
subgroup. Relating this index to the number of covering sheets is separate. -/
theorem hom_range_finiteIndex_of_injective_cyclic {G J : Type*} [Group G] [Group J]
    [Nontrivial G] [IsCyclic J] (Φ : G →* J) (hΦ : Injective Φ) : Φ.range.FiniteIndex :=
  cyclic_subgroup_finiteIndex_of_ne_bot Φ.range (hom_range_ne_bot_of_injective Φ hΦ)

/-- Apply the index argument to a deck homomorphism associated with an
injective lift. The source group must be nontrivial, as in the paper. -/
theorem intertwined_deck_hom_range_finiteIndex
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N)
    [Nontrivial (discDeckGroup p)] [IsCyclic (discDeckGroup q)]
    (g : unitDisc → unitDisc) (hg : Injective g)
    (Φ : discDeckGroup p →* discDeckGroup q)
    (hΦ : ∀ γ z, (Φ γ).val.val (g z) = g (γ.val.val z)) : Φ.range.FiniteIndex :=
  hom_range_finiteIndex_of_injective_cyclic Φ (intertwined_deck_hom_injective p q g hg Φ hΦ)

end MCWDClassification
