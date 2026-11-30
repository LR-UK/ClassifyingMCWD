module
public import MCWDClassification.DeckGeometry
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Holomorphic disc automorphisms, represented by homeomorphisms whose
forward and inverse maps are holomorphic. -/
def discAutomorphismSubgroup : Subgroup (unitDisc ≃ₜ unitDisc) where
  carrier := {e | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e : unitDisc → unitDisc) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (e.symm : unitDisc → unitDisc)}
  one_mem' := ⟨mdifferentiable_id, mdifferentiable_id⟩
  mul_mem' := by
    intro e f he hf
    exact ⟨he.1.comp hf.1, hf.2.comp he.2⟩
  inv_mem' := by
    intro e he
    exact ⟨he.2, he.1⟩

abbrev DiscAut := ↥discAutomorphismSubgroup

/-- The algebraic deck group inside the holomorphic automorphism group.
Its topological discreteness is a separate obligation. -/
def discDeckGroup {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) : Subgroup DiscAut where
  carrier := {e | ∀ z, p.projection (e.val z) = p.projection z}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro e f he hf z
    exact (he (f.val z)).trans (hf z)
  inv_mem' := by
    intro e he z
    have h := he (e.val.symm z)
    change p.projection (e.val.symm z) = p.projection z
    simpa only [Homeomorph.apply_symm_apply] using h.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A deck automorphism fixing any point is the identity. -/
theorem discDeckGroup_eq_one_of_fixed (p : DiscCover M) (e : discDeckGroup p)
    (a : unitDisc) (ha : e.val.val a = a) : e = 1 := by
  have hd : p.projection ∘ e.val.val = p.projection := funext e.property
  have hid := deck_eq_id_of_fixed_point p e.val.val hd a ha
  apply Subtype.ext
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  change e.val.val z = z
  exact congrFun hid z

/-- The deck action has no fixed points for nonidentity elements. -/
theorem discDeckGroup_fixed_point_free (p : DiscCover M) (e : discDeckGroup p)
    (he : e ≠ 1) (a : unitDisc) : e.val.val a ≠ a := by
  intro ha
  exact he (discDeckGroup_eq_one_of_fixed p e a ha)

/-- Holomorphic deck transitivity, now as an element of the actual subgroup. -/
theorem exists_discDeckGroup_element (p : DiscCover M) (a b : unitDisc)
    (hab : p.projection a = p.projection b) :
    ∃ e : discDeckGroup p, e.val.val a = b := by
  obtain ⟨e, he, hdeck, hh, hi⟩ := exists_holomorphic_deck p a b hab
  let E : DiscAut := ⟨e, hh, hi⟩
  have hE : E ∈ discDeckGroup p := fun z => congrFun hdeck z
  exact ⟨⟨E, hE⟩, he⟩

/-- Covering fibres are precisely deck-group orbits. -/
theorem discCover_fibre_eq_deck_range (p : DiscCover M) (a : unitDisc) :
    {b | p.projection b = p.projection a} =
      Set.range (fun e : discDeckGroup p => e.val.val a) := by
  ext b
  constructor
  · intro hb
    obtain ⟨e, he⟩ := exists_discDeckGroup_element p a b hb.symm
    exact ⟨e, he⟩
  · rintro ⟨e, rfl⟩
    exact e.property a

end MCWDClassification
