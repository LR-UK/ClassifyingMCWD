module
public import MCWDClassification.DiscreteDiscGroupOrbits
public import MCWDClassification.DeckDiscreteDescent

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Equivariance makes the preimage of a full limit-group orbit deck invariant. -/
theorem limit_orbit_preimage_deckInvariant
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (G : unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
    (Ψ : discDeckGroup p →* H)
    (hΨ : ∀ γ u, G (γ.val.val u) = (Ψ γ).val.val (G u)) (a : unitDisc) :
    DeckInvariant p (G ⁻¹' {b | ∃ e : H, e.val.val a = b}) := by
  intro γ u hu
  obtain ⟨e, he⟩ := hu
  refine ⟨Ψ γ * e, ?_⟩
  change (Ψ γ).val.val (e.val.val a) = G (γ.val.val u)
  rw [he, hΨ]

/-- The thick-case topological descent in Proposition 4.8: discrete group
orbit, nonconstant holomorphic preimage, then deck-invariant projection. -/
theorem isDiscrete_projected_limit_orbit
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (G : unitDisc → unitDisc)
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hn : ¬ ∃ c : unitDisc, ∀ x, G x = c)
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (Ψ : discDeckGroup p →* H)
    (hΨ : ∀ γ u, G (γ.val.val u) = (Ψ γ).val.val (G u)) (a : unitDisc) :
    IsDiscrete (p.projection '' (G ⁻¹' {b | ∃ e : H, e.val.val a = b})) := by
  exact isDiscrete_image_of_deckInvariant p _
    (limit_orbit_preimage_deckInvariant p G H Ψ hΨ a)
    (disc_nonconstant_preimage_discrete G hG hn _ (discrete_discSubgroup_orbit H a))

end MCWDClassification
