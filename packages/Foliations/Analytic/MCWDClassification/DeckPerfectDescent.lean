module
public import MCWDClassification.HolomorphicLevelPerfect
public import MCWDClassification.DeckInvariantDescent

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Local injectivity of a covering preserves the absence of isolated points
under projection. -/
theorem preperfect_discCover_image
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (S : Set unitDisc) (hS : Preperfect S) :
    Preperfect (p.projection '' S) := by
  rw [preperfect_iff_nhds]
  rintro w ⟨x, hx, rfl⟩ U hU
  obtain ⟨e, hxE, hep⟩ := p.covering.isLocalHomeomorph x
  have hV : e.source ∩ p.projection ⁻¹' U ∈ 𝓝 x :=
    inter_mem (e.open_source.mem_nhds hxE)
      (p.holomorphic.continuous.continuousAt.preimage_mem_nhds hU)
  obtain ⟨y, ⟨⟨hyE, hyU⟩, hyS⟩, hne⟩ :=
    preperfect_iff_nhds.mp hS x hx _ hV
  refine ⟨p.projection y, ⟨hyU, mem_image_of_mem p.projection hyS⟩, ?_⟩
  intro heq
  apply hne
  apply e.injOn hyE hxE
  simpa only [hep] using heq

/-- A closed, deck-invariant set with no isolated points has perfect image
on the surface. This is the final topological descent for thin grand orbits. -/
theorem perfect_discCover_image_of_deckInvariant
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (S : Set unitDisc) (hS : Perfect S)
    (hi : DeckInvariant p S) : Perfect (p.projection '' S) :=
  ⟨isClosed_image_of_deckInvariant p S hi hS.closed,
    preperfect_discCover_image p S hS.acc⟩

end MCWDClassification
