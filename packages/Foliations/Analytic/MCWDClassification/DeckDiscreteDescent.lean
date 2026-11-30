module
public import MCWDClassification.DeckInvariantDescent
public import Mathlib.Topology.DiscreteSubset

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- The discreteness descent at manuscript lines 987–988. Saturation under
the deck action prevents other sheets from introducing extra image points
into the projected isolating neighbourhood. -/
theorem isDiscrete_image_of_deckInvariant (p : DiscCover M) (S : Set unitDisc)
    (hS : DeckInvariant p S) (hdisc : IsDiscrete S) : IsDiscrete (p.projection '' S) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨V, hVopen, hV⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc x hx
  refine ⟨p.projection '' V, p.covering.isOpenMap V hVopen, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hyS⟩
    have huS : u ∈ S := by
      rw [← preimage_image_eq_of_deckInvariant p S hS]
      exact hyS
    have hux : u = x := by
      have hmem : u ∈ V ∩ S := ⟨hu, huS⟩
      rw [hV] at hmem
      exact hmem
    simp only [hux, mem_singleton_iff]
  · intro hy
    have hyx : y = p.projection x := hy
    subst y
    have hxV : x ∈ V := by
      have hmem : x ∈ V ∩ S := by
        rw [hV]
        exact mem_singleton x
      exact hmem.1
    exact ⟨⟨x, hxV, rfl⟩, ⟨x, hx, rfl⟩⟩

end MCWDClassification
