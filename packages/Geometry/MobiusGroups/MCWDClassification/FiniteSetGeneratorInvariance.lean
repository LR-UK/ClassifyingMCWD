module
public import MCWDClassification.StageFixedSetInvariance

@[expose] public section
open Set AreaDeficit.Surfaces
namespace MCWDClassification

/-- On a finite set, inverse invariance under a bijection implies forward invariance. -/
theorem mapsTo_homeomorph_of_inverse_finite {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) (B : Set X) (hB : B.Finite) (h : MapsTo e.symm B B) : MapsTo e B B := by
  have hs := ((hB.injOn_iff_bijOn_of_mapsTo h).mp e.symm.injective.injOn).surjOn
  intro x hx
  obtain ⟨y, hy, he⟩ := hs hx
  have hxy : e x = y := by rw [← he]; exact e.apply_symm_apply y
  exact hxy ▸ hy

/-- Generator invariance of a finite closed-disc set extends to the whole
representation image. Both forward and inverse preservation are retained. -/
theorem representation_preserves_finite_set_of_generators
    {A : Type*} [Group A] (S : Set A) (hgen : Subgroup.closure S = ⊤)
    (ρ : A →* DiscAut) (B : Set ClosedDisc) (hB : B.Finite)
    (hS : ∀ a ∈ S, MapsTo (discAutClosedSelfMap (ρ a)⁻¹) B B) :
    ∀ a : A, MapsTo (discAutClosedSelfMap (ρ a)) B B := by
  let K : Subgroup A :=
    { carrier := {a | MapsTo (discAutClosedSelfMap (ρ a)) B B ∧
        MapsTo (discAutClosedSelfMap (ρ a)⁻¹) B B}
      one_mem' := by constructor <;> intro p hp <;> simpa only [map_one, inv_one, discAutClosedSelfMap_one] using hp
      mul_mem' := by
        intro a b ha hb
        constructor
        · intro p hp
          simpa only [map_mul, discAutClosedSelfMap_mul] using ha.1 (hb.1 hp)
        · intro p hp
          simpa only [map_mul, mul_inv_rev, discAutClosedSelfMap_mul] using hb.2 (ha.2 hp)
      inv_mem' := by
        intro a ha
        simpa only [mem_ofPred_eq, map_inv, inv_inv] using ha.symm }
  have hSK : S ⊆ K := by
    intro a ha
    have hi := hS a ha
    exact ⟨mapsTo_homeomorph_of_inverse_finite (discAutClosedHomeomorph (ρ a)) B hB hi, hi⟩
  have htop : K = ⊤ := top_unique (by rw [← hgen]; exact (Subgroup.closure_le K).mpr hSK)
  intro a
  have ha : a ∈ K := by rw [htop]; trivial
  exact ha.1

end MCWDClassification
