module
public import MCWDClassification.SurfaceTriangleAttachmentConstruction
public import MCWDClassification.External.DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation
public import MCWDClassification.External.DifferentialGeometry.Topology.Category.TopCat.Adjunction

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- Identify the concrete adjunction quotient with the already constructed
canonical triangle attachment, using the existing pushout identification. -/
def surfaceTriangleAdjunctionHomeomorph
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    DifferentialGeometry.Topology.AdjunctionSpace boundaryι g ≃ₜ attachSurfaceTriangle X g :=
  TopCat.homeoOfIso (DifferentialGeometry.TopCat.Adjunction.isPushout boundaryι g).isoPushout

/-- Attaching the disk along an embedded boundary circle preserves the
Hausdorff property. Compactness is proved independently for the actual pushout. -/
theorem attachSurfaceTriangle_t2Space
    (X : TopCat) [T2Space X] (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) : T2Space (attachSurfaceTriangle X g) := by
  let : CompactSpace (boundary (Fin 3)) :=
    (isClosedEmbedding_boundaryι (I := Fin 3)).compactSpace
  let : T2Space (DifferentialGeometry.Topology.AdjunctionSpace boundaryι g) :=
    DifferentialGeometry.Topology.Manifold.Attachment.adjunction_t2Space boundaryι g
      isClosedEmbedding_boundaryι.injective hg boundaryι.hom.continuous g.hom.continuous
  exact (surfaceTriangleAdjunctionHomeomorph X g).t2Space

/-- For an injective boundary attachment, the whole disk also embeds closedly. -/
theorem attachSurfaceTriangle_disk_isClosedEmbedding
    (X : TopCat) [T2Space X] (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hg : Injective g) : IsClosedEmbedding (pushout.inl boundaryι g) := by
  let : T2Space (pushout (boundaryι (I := Fin 3)) g : TopCat) := attachSurfaceTriangle_t2Space X g hg
  exact (pushout.inl boundaryι g).hom.continuous.isClosedEmbedding
    (DifferentialGeometry.TopCat.Pushout.injective_inr
      (attachSurfaceTriangle_isPushout X g).flip hg)

/-- The actual attachment is connected when the original core is connected. -/
theorem connectedSpace_attachSurfaceTriangle
    (X : TopCat) [ConnectedSpace X] (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    ConnectedSpace (attachSurfaceTriangle X g) := by
  let : ContractibleSpace (coordinateSet ℝ (Fin 3)) :=
    (convex_coordinateSet ℝ (Fin 3)).contractibleSpace
      ⟨_, single_mem_coordinateSet ℝ (0 : Fin 3)⟩
  let : Nonempty (boundary (Fin 3)) := by
    refine ⟨⟨⟨Pi.single 0 (1 : ℝ), single_mem_coordinateSet ℝ (0 : Fin 3)⟩, ?_⟩⟩
    change ∃ i : Fin 3, (Pi.single (M := fun _ : Fin 3 => ℝ) 0 (1 : ℝ)) i = 0
    exact ⟨1, by simp⟩
  let : ConnectedSpace (DifferentialGeometry.Topology.AdjunctionSpace boundaryι g) :=
    DifferentialGeometry.Topology.connectedSpace_adjunctionSpace boundaryι g
  exact (surfaceTriangleAdjunctionHomeomorph X g).surjective.connectedSpace
    (surfaceTriangleAdjunctionHomeomorph X g).continuous

end MCWDClassification
#print axioms MCWDClassification.surfaceTriangleAdjunctionHomeomorph
#print axioms MCWDClassification.attachSurfaceTriangle_t2Space
#print axioms MCWDClassification.attachSurfaceTriangle_disk_isClosedEmbedding
#print axioms MCWDClassification.connectedSpace_attachSurfaceTriangle
