module
public import MCWDClassification.DeckOrbitQuotient

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- Invariance under every deck transformation of the given universal cover. -/
def DeckInvariant (p : DiscCover M) (S : Set unitDisc) : Prop :=
  ∀ γ : discDeckGroup p, ∀ u ∈ S, γ.val.val u ∈ S

/-- An invariant set contains every covering fibre that it meets. -/
theorem preimage_image_eq_of_deckInvariant (p : DiscCover M) (S : Set unitDisc)
    (hS : DeckInvariant p S) : p.projection ⁻¹' (p.projection '' S) = S := by
  ext u
  constructor
  · rintro ⟨v, hv, hvu⟩
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p v u hvu
    exact hγ ▸ hS γ v hv
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- The closed-image descent used at manuscript line 984, with closedness
and deck invariance both explicit. No disputed limit-function step is used. -/
theorem isClosed_image_of_deckInvariant (p : DiscCover M) (S : Set unitDisc)
    (hS : DeckInvariant p S) (hclosed : IsClosed S) : IsClosed (p.projection '' S) := by
  apply (discCover_isQuotientMap p).isCoinducing.isClosed_preimage.mp
  rw [preimage_image_eq_of_deckInvariant p S hS]
  exact hclosed

/-- Closure commutes with projection for a deck-invariant set. This uses the
actual covering's openness and continuity, not a closed-map assumption. -/
theorem image_closure_of_deckInvariant (p : DiscCover M) (S : Set unitDisc)
    (hS : DeckInvariant p S) : p.projection '' closure S = closure (p.projection '' S) := by
  have h : p.projection ⁻¹' closure (p.projection '' S) = closure S := by
    rw [p.covering.isOpenMap.preimage_closure_eq_closure_preimage p.holomorphic.continuous,
      preimage_image_eq_of_deckInvariant p S hS]
  rw [← h, image_preimage_eq _ p.surjective]

/-- The nowhere-density descent used in Proposition 4.8: a deck-invariant
nowhere dense set on the disc has nowhere dense image on the surface. -/
theorem interior_closure_image_eq_empty_of_deckInvariant
    (p : DiscCover M) (S : Set unitDisc) (hS : DeckInvariant p S)
    (hthin : interior (closure S) = ∅) :
    interior (closure (p.projection '' S)) = ∅ := by
  apply p.surjective.preimage_injective
  rw [p.covering.isOpenMap.preimage_interior_eq_interior_preimage p.holomorphic.continuous,
    p.covering.isOpenMap.preimage_closure_eq_closure_preimage p.holomorphic.continuous,
    preimage_image_eq_of_deckInvariant p S hS, hthin, preimage_empty]

end MCWDClassification
