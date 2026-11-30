module
public import MCWDClassification.GrandOrbitOrbitClosure
public import MCWDClassification.DeckInvariantDescent

@[expose] public section
open Set Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The closure passage in Proposition 4.8: first use openness of the limit
map, then descend through the covering using deck invariance. -/
theorem closure_projected_limit_orbit
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (G : unitDisc → unitDisc)
    (hG : Continuous G) (hopen : IsOpenMap G)
    (S : Set DiscAut) (H : ClosedSubgroup DiscAut)
    (hS : closure S = (H : Set DiscAut)) (a : unitDisc)
    (hinv : DeckInvariant p (G ⁻¹' ((fun e : DiscAut => e.val (G a)) '' S))) :
    closure (p.projection '' (G ⁻¹' ((fun e : DiscAut => e.val (G a)) '' S))) =
      p.projection '' (G ⁻¹' {b | ∃ e : H, e.val.val (G a) = b}) := by
  rw [← image_closure_of_deckInvariant p _ hinv,
    ← hopen.preimage_closure_eq_closure_preimage hG,
    closure_disc_orbit_of_dense_subset S H hS (G a)]

end MCWDClassification
