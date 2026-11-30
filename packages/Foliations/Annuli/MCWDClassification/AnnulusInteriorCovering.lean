module
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Restricting the existing annulus coverings to their interiors -/
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Restrict a covering to corresponding subsets, using Mathlib's preimage restriction. -/
theorem covering_restrict_of_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) {S s : Set X} {T t : Set Y}
    (hm : MapsTo f S T)
    (hc : IsCoveringMap (fun x : S => (⟨f x,hm x.property⟩ : T)))
    (hsurj : Surjective (fun x : S => (⟨f x,hm x.property⟩ : T)))
    (hs : s ⊆ S) (ht : t ⊆ T)
    (hpre : ∀ x ∈ S, f x ∈ t ↔ x ∈ s) :
    ∃ hm' : MapsTo f s t,
      IsCoveringMap (fun x : s => (⟨f x,hm' x.property⟩ : t)) ∧
      Surjective (fun x : s => (⟨f x,hm' x.property⟩ : t)) := by
  let fS : S → T := fun x => ⟨f x,hm x.property⟩
  let Q : Set T := Subtype.val ⁻¹' t
  let R : Set S := fS ⁻¹' Q
  let es : s ≃ₜ R := {
    toFun := fun x => ⟨⟨x,hs x.property⟩,(hpre x (hs x.property)).mpr x.property⟩
    invFun := fun x => ⟨x.1.1,(hpre x.1 x.1.property).mp x.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let et : Q ≃ₜ t := {
    toFun := fun y => ⟨y.1.1,y.property⟩
    invFun := fun y => ⟨⟨y,ht y.property⟩,y.property⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let hm' : MapsTo f s t := fun x hx => (hpre x (hs hx)).mpr hx
  refine ⟨hm',?_,?_⟩
  · exact ((hc.restrictPreimage Q).comp_homeomorph es).homeomorph_comp et
  · intro y
    obtain ⟨x,hx⟩ := hsurj ⟨y,ht y.property⟩
    have hxy : f (x : X) = (y : Y) := congrArg Subtype.val hx
    refine ⟨⟨x,(hpre x x.property).mp (hxy.symm ▸ y.property)⟩,?_⟩
    exact Subtype.ext hxy

/-- A surjective covering onto a subset is a covering onto its image in the ambient space. -/
theorem covering_rangeFactorization_subtype
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set Y} (f : X → T) (hc : IsCoveringMap f) (hs : Surjective f) :
    IsCoveringMap (Set.rangeFactorization (fun x : X => (f x : Y))) := by
  have heq : Set.range (fun x : X => (f x : Y)) = T := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (f x).property
    · intro hy
      obtain ⟨x,hx⟩ := hs ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  let e : T ≃ₜ Set.range (fun x : X => (f x : Y)) :=
    (Homeomorph.setCongr heq).symm
  change IsCoveringMap (e ∘ f)
  exact hc.homeomorph_comp e

/-- Passing from a subset codomain to its ambient space does not change a covering onto its image. -/
theorem covering_rangeFactorization_coe
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Set Y} (f : X → T) (hc : IsCoveringMap (Set.rangeFactorization f)) :
    IsCoveringMap (Set.rangeFactorization (fun x : X => (f x : Y))) := by
  let e := Topology.IsEmbedding.subtypeVal.homeomorphImage (Set.range f)
  have heq : ((↑) : T → Y) '' Set.range f = Set.range (fun x : X => (f x : Y)) := by
    rw [← Set.range_comp]
    rfl
  let e' := e.trans (Homeomorph.setCongr heq)
  convert hc.homeomorph_comp e' using 1
  funext x
  apply Subtype.ext
  rfl

end MCWDClassification
