module
public import MCWDClassification.SurfaceClosedCoverHomeomorph
public import MCWDClassification.SurfaceTriangleAttachmentTopology

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace SurfacePushoutPatch
variable {A D X P : TopCat} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P}

/-- Matching open patches on the two sides of an embedded gluing have
exactly their original preimages in the actual pushout. -/
theorem preimage_left
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    r ⁻¹' (r '' U ∪ b '' V) = U := by
  rw [preimage_union,preimage_image_eq _ (DifferentialGeometry.TopCat.Pushout.injective_inr h.flip hg),
    DifferentialGeometry.TopCat.Pushout.preimage_inl_image_inr h hf]
  apply union_eq_self_of_subset_right
  rw [← hm]
  exact image_preimage_subset f U

/-- The symmetric preimage identity for an actual gluing patch. -/
theorem preimage_right
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    b ⁻¹' (r '' U ∪ b '' V) = V := by
  rw [union_comm]
  exact preimage_left h.flip hg hf V U hm.symm

/-- The union of two matching open patches is open in the actual
pushout, including at the glued boundary points. -/
theorem isOpen
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V)
    (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (r '' U ∪ b '' V) := by
  apply (DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages h _).mpr
  rw [preimage_left h hf hg U V hm,preimage_right h hf hg U V hm]
  exact ⟨hU,hV⟩

/-- On a saturated gluing patch, a piece is the intersection with the
range of that whole closed embedding. This makes the piece relatively closed. -/
theorem left_piece_eq_range
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    r '' U = (r '' U ∪ b '' V) ∩ range r := by
  calc
    r '' U = r '' (r ⁻¹' (r '' U ∪ b '' V)) :=
      congrArg (Set.image r) (preimage_left h hf hg U V hm).symm
    _ = (r '' U ∪ b '' V) ∩ range r := image_preimage_eq_inter_range

/-- The symmetric relative-closedness identity for the other piece. -/
theorem right_piece_eq_range
    (h : IsPushout f g r b) (hf : Injective f) (hg : Injective g)
    (U : Set D) (V : Set X) (hm : f ⁻¹' U = g ⁻¹' V) :
    b '' V = (r '' U ∪ b '' V) ∩ range b := by
  rw [union_comm]
  exact left_piece_eq_range h.flip hg hf V U hm.symm

end SurfacePushoutPatch

/-- An embedded source patch is homeomorphic to its image regarded inside
any larger patch. This retains the actual gluing map, without choosing a
new abstract copy of either side. -/
def embeddedPatchHomeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsEmbedding f)
    (U : Set X) (W : Set Y) (hUW : f '' U ⊆ W) :
    U ≃ₜ {y : W | y.val ∈ f '' U} := by
  let u : U → {y : W | y.val ∈ f '' U} :=
    fun x => ⟨⟨f x.val,hUW ⟨x.val,x.property,rfl⟩⟩,⟨x.val,x.property,rfl⟩⟩
  have hu : IsEmbedding u :=
    IsEmbedding.subtypeVal.of_comp_iff.mp
      (IsEmbedding.subtypeVal.of_comp_iff.mp (hf.comp IsEmbedding.subtypeVal))
  apply hu.toHomeomorphOfSurjective
  rintro ⟨y,x,hx,hxy⟩
  refine ⟨⟨x,hx⟩,?_⟩
  exact Subtype.ext (Subtype.ext hxy)

/-- The patch homeomorphism is the original embedding on points. -/
theorem embeddedPatchHomeomorph_apply_val
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsEmbedding f)
    (U : Set X) (W : Set Y) (hUW : f '' U ⊆ W) (x : U) :
    (embeddedPatchHomeomorph f hf U W hUW x).val.val = f x.val := rfl

end MCWDClassification
#print axioms MCWDClassification.SurfacePushoutPatch.preimage_left
#print axioms MCWDClassification.SurfacePushoutPatch.preimage_right
#print axioms MCWDClassification.SurfacePushoutPatch.isOpen
#print axioms MCWDClassification.SurfacePushoutPatch.left_piece_eq_range
#print axioms MCWDClassification.SurfacePushoutPatch.right_piece_eq_range
#print axioms MCWDClassification.embeddedPatchHomeomorph
#print axioms MCWDClassification.embeddedPatchHomeomorph_apply_val
