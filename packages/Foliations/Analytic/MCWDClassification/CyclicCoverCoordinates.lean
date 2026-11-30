module
public import MCWDClassification.CyclicTranslationOrbits
public import MCWDClassification.DeckTopology

@[expose] public section
open Set Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- For a nontrivial cyclic deck group acting as translations, the actual
covering fibres are exactly congruence classes modulo a nonzero real period.
This identifies the relation to be classified in the annulus step of line 796. -/
theorem exists_covering_translation_period
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    [IsCyclic (discDeckGroup p)] [Nontrivial (discDeckGroup p)]
    (φ : ℂ → ℂ) (hinj : Set.InjOn φ (ball (0 : ℂ) 1))
    (ht : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ a b : unitDisc,
      (p.projection a = p.projection b ↔
        ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • t : ℝ) : ℂ)) := by
  let H := discDeckClosedSubgroup p
  let : IsCyclic H := inferInstanceAs (IsCyclic (discDeckGroup p))
  let : Nontrivial H := inferInstanceAs (Nontrivial (discDeckGroup p))
  have htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ z : unitDisc,
      φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ) := by
    intro γ hγ
    exact ht ⟨γ, hγ⟩
  obtain ⟨t, ht0, horb⟩ := exists_nonzero_translation_period H φ hinj htrans
  refine ⟨t, ht0, fun a b => ?_⟩
  constructor
  · intro hp
    exact (horb a b).mp (exists_discDeckGroup_element p a b hp)
  · intro hab
    obtain ⟨γ, hγ⟩ := (horb a b).mpr hab
    have hp := γ.property a
    rw [hγ] at hp
    exact hp.symm

end MCWDClassification
