module
public import MCWDClassification.SmallDeckSelection

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The nearest nonzero point of the zero fibre gives a nonidentity deck
map realising twice the injectivity radius, as used in Lemma 4.3. -/
theorem exists_minimising_deck_displacement
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (hnot : ¬ SimplyConnectedSpace M) :
    ∃ γ : discDeckGroup p, γ ≠ 1 ∧
      injectivityRadius p (p.projection discZero) =
        ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (γ.val.val discZero : ℂ) / 2) := by
  obtain ⟨b, hb, hne, _, hmin⟩ := exists_minimising_nontrivial_lift p hnot discZero
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p discZero b hb.symm
  refine ⟨γ, ?_, ?_⟩
  · intro he
    apply hne
    rw [← hγ, he]
    rfl
  · rw [hγ]
    exact lemma_2_11 p hnot _ rfl b hb hne hmin

end MCWDClassification
