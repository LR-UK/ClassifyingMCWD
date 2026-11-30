module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
open Set Function
namespace MCWDClassification

/-- A connected open coordinate domain mapped homeomorphically onto S
is the entire component of the preimage of S containing its base point.
The continuous inverse makes the domain relatively closed in that preimage. -/
theorem open_coordinate_domain_eq_preimage_component
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (q : X → Y) (hq : Continuous q) (A : Set X) (hAo : IsOpen A)
    (hAc : IsPreconnected A) (S : Set Y) (E : A ≃ₜ S)
    (hE : ∀ x : A, (E x : Y) = q x) (a : X) (ha : a ∈ A) :
    A = connectedComponentIn (q ⁻¹' S) a := by
  have hAS : A ⊆ q ⁻¹' S := by
    intro x hx
    change q x ∈ S
    rw [← hE ⟨x, hx⟩]
    exact (E ⟨x, hx⟩).property
  have hsub : A ⊆ connectedComponentIn (q ⁻¹' S) a :=
    hAc.subset_connectedComponentIn ha hAS
  let C := connectedComponentIn (q ⁻¹' S) a
  let : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let f : C → S := fun x => ⟨q x, connectedComponentIn_subset (q ⁻¹' S) a x.property⟩
  have hf : Continuous f := (hq.comp continuous_subtype_val).subtype_mk _
  let R : C → X := fun x => (E.symm (f x) : X)
  have hR : Continuous R := continuous_subtype_val.comp (E.symm.continuous.comp hf)
  let B : Set C := Subtype.val ⁻¹' A
  have hBeq : B = {x : C | R x = (x : X)} := by
    ext x
    constructor
    · intro hx
      have hfx : f x = E ⟨x, hx⟩ := Subtype.ext (hE ⟨x, hx⟩).symm
      change (E.symm (f x) : X) = x
      rw [hfx, E.symm_apply_apply]
    · intro hx
      have hm := (E.symm (f x)).property
      change R x ∈ A at hm
      change R x = (x : X) at hx
      change (x : X) ∈ A
      exact hx ▸ hm
  have hBc : IsClosed B := by
    rw [hBeq]
    exact isClosed_eq hR continuous_subtype_val
  have hBo : IsOpen B := hAo.preimage continuous_subtype_val
  have hBu : B = univ := (show IsClopen B from ⟨hBc, hBo⟩).eq_univ
    ⟨⟨a, hsub ha⟩, ha⟩
  apply Subset.antisymm hsub
  intro x hx
  have hb : (⟨x, hx⟩ : C) ∈ B := by rw [hBu]; trivial
  exact hb

end MCWDClassification
