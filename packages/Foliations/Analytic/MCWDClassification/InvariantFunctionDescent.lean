module
public import MCWDClassification.DeckOrbitQuotient

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace Y]

/-- A continuous deck-invariant function descends uniquely to the surface.
This is the well-definedness step in Theorem 5.1, source lines 1124–1133. -/
theorem existsUnique_continuousMap_of_deckInvariant (p : DiscCover M)
    (g : C(unitDisc, Y))
    (hinv : ∀ γ : discDeckGroup p, ∀ x, g (γ.val.val x) = g x) :
    ∃! u : C(M, Y), ∀ x, u (p.projection x) = g x := by
  let q : C(unitDisc, M) := ⟨p.projection, p.holomorphic.continuous⟩
  have hq : IsQuotientMap q := discCover_isQuotientMap p
  have hfac : FactorsThrough g q := by
    intro a b hab
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p a b hab
    rw [← hγ]
    exact (hinv γ a).symm
  let u := hq.lift g hfac
  have hu (x : unitDisc) : u (p.projection x) = g x :=
    congrArg (fun f : C(unitDisc, Y) => f x) (hq.lift_comp g hfac)
  refine ⟨u, hu, ?_⟩
  intro v hv
  ext y
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [hv, hu]

omit [TopologicalSpace Y] in
/-- Descent preserves the exact range, hence also positivity and bounds. -/
theorem range_eq_of_cover_descent (p : DiscCover M) (g : unitDisc → Y)
    (u : M → Y) (hu : ∀ x, u (p.projection x) = g x) : range u = range g := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := p.surjective a
    exact ⟨x, (hu x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨p.projection x, hu x⟩

end MCWDClassification
