module
public import MCWDClassification.FiniteJordanTriangleAttachments
public import MCWDClassification.SurfacePushoutOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification
namespace JordanTriangleAttachments

/-- The original carrier remains closed embedded at every actual finite stage. -/
theorem isClosedEmbedding
    {X P : TopCat} {i : X ⟶ P} {L : List (Set X)}
    (h : JordanTriangleAttachments X P i L) : IsClosedEmbedding i := by
  induction h with
  | nil => exact (Homeomorph.refl X).isClosedEmbedding
  | snoc previous C g hg himage ih =>
    exact (attachSurfaceTriangle_core_isClosedEmbedding _ g).comp ih

set_option backward.isDefEq.respectTransparency false in
/-- An original open patch disjoint from every already filled circle
remains open in the actual finite filling. This justifies reuse of the
original boundary charts at subsequent, disjoint attachments. -/
theorem isOpen_image_of_disjoint
    {X P : TopCat} {i : X ⟶ P} {L : List (Set X)}
    (h : JordanTriangleAttachments X P i L)
    (V : Set X) (hV : IsOpen V)
    (hdis : ∀ C ∈ L, Disjoint V C) :
    IsOpen (i '' V) := by
  induction h with
  | nil => simpa using hV
  | @snoc P i L previous C g hg himage ih =>
    have hprev : IsOpen (i '' V) :=
      ih (fun D hD => hdis D (List.mem_append.mpr (Or.inl hD)))
    have hVC : Disjoint V C := hdis C (by simp)
    have himdis : Disjoint (i '' V) (range g) := by
      rw [himage]
      apply Set.disjoint_left.mpr
      rintro x ⟨v,hv,hvx⟩ ⟨c,hc,hcx⟩
      have hvc : v = c := previous.isClosedEmbedding.injective (hvx.trans hcx.symm)
      exact Set.disjoint_left.mp hVC hv (hvc.symm ▸ hc)
    let b : P ⟶ attachSurfaceTriangle P g := pushout.inr boundaryι g
    have heq : b '' (i '' V) = (i ≫ b) '' V := by
      rw [image_image]
      rfl
    change IsOpen ((i ≫ b) '' V)
    rw [← heq]
    apply (DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages
      (attachSurfaceTriangle_isPushout P g) _).mpr
    have hge : g ⁻¹' (i '' V) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact Set.disjoint_left.mp himdis ht ⟨t,rfl⟩
    dsimp only [b,attachSurfaceTriangle]
    rw [DifferentialGeometry.TopCat.Pushout.preimage_inl_image_inr
      (attachSurfaceTriangle_isPushout P g) isClosedEmbedding_boundaryι.injective,
      hge,image_empty,
      preimage_image_eq _ (attachSurfaceTriangle_core_isClosedEmbedding P g).injective]
    exact ⟨isOpen_empty,hprev⟩

end JordanTriangleAttachments
end MCWDClassification
#print axioms MCWDClassification.JordanTriangleAttachments.isClosedEmbedding
#print axioms MCWDClassification.JordanTriangleAttachments.isOpen_image_of_disjoint
