module
public import MCWDClassification.DeckTopology
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section
open Set Function Topology
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- The orbit relation of the actual holomorphic deck action on the disc. -/
def discDeckOrbitSetoid (p : DiscCover M) : Setoid unitDisc where
  r a b := ∃ γ : discDeckGroup p, γ.val.val a = b
  iseqv := by
    constructor
    · intro a
      exact ⟨1, rfl⟩
    · intro a b h
      obtain ⟨γ, rfl⟩ := h
      exact ⟨γ⁻¹, γ.val.val.symm_apply_apply a⟩
    · intro a b c hab hbc
      obtain ⟨γ, hγ⟩ := hab
      obtain ⟨δ, hδ⟩ := hbc
      refine ⟨δ * γ, ?_⟩
      change δ.val.val (γ.val.val a) = c
      rw [hγ, hδ]

/-- Covering fibres coincide exactly with deck orbits. -/
theorem discDeckOrbitSetoid_eq_ker (p : DiscCover M) :
    discDeckOrbitSetoid p = Setoid.ker p.projection := by
  apply Setoid.ext
  intro a b
  change (∃ γ : discDeckGroup p, γ.val.val a = b) ↔ p.projection a = p.projection b
  constructor
  · rintro ⟨γ, rfl⟩
    exact (γ.property a).symm
  · exact exists_discDeckGroup_element p a b

/-- The covering projection is a quotient map, using openness and surjectivity
of the actual disc cover rather than adding a quotient-topology hypothesis. -/
theorem discCover_isQuotientMap (p : DiscCover M) : IsQuotientMap p.projection :=
  p.covering.isOpenMap.isQuotientMap p.holomorphic.continuous p.surjective

/-- A hyperbolic surface is homeomorphic to its universal disc cover modulo
the deck action. This is the quotient-space step underlying the connectivity
inference at line 796; it is not itself the annulus classification. -/
def discDeckOrbitQuotientHomeomorph (p : DiscCover M) :
    Quotient (discDeckOrbitSetoid p) ≃ₜ M := by
  rw [discDeckOrbitSetoid_eq_ker]
  exact IsQuotientMap.homeomorph (f := ⟨p.projection, p.holomorphic.continuous⟩)
    (discCover_isQuotientMap p)

end MCWDClassification
