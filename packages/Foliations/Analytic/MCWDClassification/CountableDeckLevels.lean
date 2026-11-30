module
public import MCWDClassification.DeckTopology
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Deck transformations are countable: evaluation injects them into a
covering fibre, a discrete subspace of the second-countable disc. -/
theorem discDeckGroup_countable
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) : Countable (discDeckGroup p) := by
  let S : Set unitDisc := p.projection ⁻¹' {p.projection discZero}
  let : DiscreteTopology S := (p.covering (p.projection discZero)).1
  let : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let ev : discDeckGroup p → S := fun γ => ⟨γ.val.val discZero, γ.property discZero⟩
  apply Function.Injective.countable (f := ev)
  intro γ δ h
  exact discDeckGroup_eval_injective p discZero (congrArg Subtype.val h)

/-- The saturation of one connected coordinate level under a covering has
only countably many coordinate values when deck transformations add constants. -/
theorem countable_coordinate_image_cover_saturation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : unitDisc → ℝ)
    (ht : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ x, u (γ.val.val x) = u x + t)
    (a : unitDisc) :
    (u '' (p.projection ⁻¹' (p.projection '' levelComponent u a))).Countable := by
  let := discDeckGroup_countable p
  choose t ht using ht
  apply (countable_range (fun γ : discDeckGroup p => u a + t γ)).mono
  rintro v ⟨x, hx, rfl⟩
  obtain ⟨b, hb, hbx⟩ := hx
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p b x hbx
  refine ⟨γ, ?_⟩
  rw [← hγ, ht γ b, (levelComponent_subset u a hb)]

end MCWDClassification
