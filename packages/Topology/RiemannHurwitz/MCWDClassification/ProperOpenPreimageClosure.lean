module
public import MCWDClassification.ProperHolomorphicPreimageComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The full compact source preimage is the actual closure of the full
open source preimage. Properness prevents additional closure points at
the source-domain boundary; openness supplies the reverse inclusion. -/
theorem proper_open_plane_preimage_closure
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (Ω : Set ℂ) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V) :
    closure ((U : Set ℂ) ∩ f ⁻¹' Ω) = (U : Set ℂ) ∩ f ⁻¹' closure Ω := by
  let g : U → V := hm.restrict f U V
  let T : Set V := (Subtype.val : V → ℂ) ⁻¹' Ω
  let Q : Set U := g ⁻¹' T
  let W := (U : Set ℂ) ∩ f ⁻¹' Ω
  let P := (U : Set ℂ) ∩ f ⁻¹' closure Ω
  have hP : IsCompact P := compact_plane_preimage_of_proper_restriction U V hm hp
    (closure Ω) hΩc hΩV
  have hWQ : (Subtype.val : U → ℂ) '' Q = W := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  apply Subset.antisymm
  · exact closure_minimal (fun z hz => ⟨hz.1, subset_closure hz.2⟩) hP.isClosed
  · intro z hz
    let x : U := ⟨z, hz.1⟩
    have hy : g x ∈ closure T :=
      V.isOpen.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage hz.2
    have hx : x ∈ closure Q := ho.preimage_closure_subset_closure_preimage hy
    have hzcl : z ∈ closure ((Subtype.val : U → ℂ) '' Q) :=
      image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩
    rw [hWQ] at hzcl
    exact hzcl

end MCWDClassification
