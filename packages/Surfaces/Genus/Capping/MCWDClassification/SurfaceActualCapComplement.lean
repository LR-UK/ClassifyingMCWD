module
public import MCWDClassification.SurfaceJordanTriangleAttachment
public import MCWDClassification.SurfaceFiniteAttachmentSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The original core meets the new whole disk exactly on the specified
attaching circle. This is a statement about the actual pushout maps. -/
theorem attachSurfaceTriangle_preimage_disk
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) :
    (pushout.inr boundaryι g) ⁻¹' range (pushout.inl boundaryι g) = range g := by
  exact DifferentialGeometry.TopCat.Pushout.preimage_inl_range_inr
    (attachSurfaceTriangle_isPushout X g).flip hg

/-- The intersection of the two actual embedded pieces is precisely
the image of the attaching circle in the filled space. -/
theorem attachSurfaceTriangle_disk_inter_core
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) :
    range (pushout.inl boundaryι g) ∩ range (pushout.inr boundaryι g) =
      (pushout.inr boundaryι g) '' range g := by
  rw [← attachSurfaceTriangle_preimage_disk X g hg]
  exact image_preimage_eq_inter_range.symm

/-- The actual whole attached triangle is an embedded closed round disk,
using the same triangle-to-disk parametrization as in the seam charts. -/
theorem attachSurfaceTriangle_exists_closedDisk_embedding
    (X : TopCat) [T2Space X] (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → attachSurfaceTriangle X g,
      IsClosedEmbedding e ∧ range e = range (pushout.inl boundaryι g) := by
  let e := (pushout.inl boundaryι g) ∘ surfaceTriangleDiskHomeomorph.symm
  refine ⟨e,(attachSurfaceTriangle_disk_isClosedEmbedding X g hg).comp
    surfaceTriangleDiskHomeomorph.symm.isClosedEmbedding,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨surfaceTriangleDiskHomeomorph.symm x,rfl⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := surfaceTriangleDiskHomeomorph.symm.surjective x
    exact ⟨z,rfl⟩

/-- Deleting the whole new disk from the actual filling leaves exactly
the embedded old core with its attaching circle deleted. -/
theorem attachSurfaceTriangle_image_compl_attaching_circle
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) :
    (pushout.inr boundaryι g) '' (range g)ᶜ =
      (range (pushout.inl boundaryι g))ᶜ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ hy
    exact hx ((Set.ext_iff.mp (attachSurfaceTriangle_preimage_disk X g hg) x).mp hy)
  · intro hy
    rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective
      (attachSurfaceTriangle_isPushout X g) y with ⟨d,hd⟩ | ⟨x,hx⟩
    · exact (hy ⟨d,hd⟩).elim
    · refine ⟨x,?_,hx⟩
      intro hxg
      have hxcap := (Set.ext_iff.mp (attachSurfaceTriangle_preimage_disk X g hg) x).mpr hxg
      exact hy (hx ▸ hxcap)

/-- The complement identification is a homeomorphism induced by the actual
core inclusion, not merely an equality of Euler characteristics. -/
def attachSurfaceTriangle_complement_homeomorph
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) :
    ↥((range g)ᶜ) ≃ₜ ↥((range (pushout.inl boundaryι g))ᶜ) :=
  ((attachSurfaceTriangle_core_isClosedEmbedding X g).isEmbedding.homeomorphImage
    (range g)ᶜ).trans
      (Homeomorph.setCongr (attachSurfaceTriangle_image_compl_attaching_circle X g hg))

end MCWDClassification
#print axioms MCWDClassification.attachSurfaceTriangle_preimage_disk
#print axioms MCWDClassification.attachSurfaceTriangle_disk_inter_core
#print axioms MCWDClassification.attachSurfaceTriangle_exists_closedDisk_embedding
#print axioms MCWDClassification.attachSurfaceTriangle_image_compl_attaching_circle
#print axioms MCWDClassification.attachSurfaceTriangle_complement_homeomorph
