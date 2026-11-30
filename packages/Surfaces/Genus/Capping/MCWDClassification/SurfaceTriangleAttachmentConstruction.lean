/-
The compactness argument below reuses the private compactSpace_pushout proof from
qinz1yang/differential-geometry, commit bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
DifferentialGeometry/Topology/SimplicialSet/Compactness.lean.
Copyright (c) 2026 DifferentialGeometry contributors.
Released under Apache 2.0 license; attribution retained.
The attachment and embedding interfaces use the same pinned TopCat pushout API.
-/
module
public import MCWDClassification.SurfaceTriangularDiskCapEuler
public import MCWDClassification.External.DifferentialGeometry.Topology.Category.TopCat.PushoutClosedEmbedding
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set CategoryTheory CategoryTheory.Limits Topology
open Convexity.StdSimplex
open DifferentialGeometry.Homology DifferentialGeometry.Simplex
open DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The actual topological pushout attaching a closed triangle to X along
the specified map of its whole boundary. No manifold property is presumed. -/
def attachSurfaceTriangle (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X) : TopCat :=
  pushout boundaryι g

/-- The canonical inclusions form the actual gluing square. -/
theorem attachSurfaceTriangle_isPushout
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    IsPushout boundaryι g (pushout.inl boundaryι g) (pushout.inr boundaryι g) :=
  IsPushout.of_hasPushout boundaryι g

/-- Attaching the compact disk to a compact space produces a compact space. -/
theorem compactSpace_attachSurfaceTriangle
    (X : TopCat) [CompactSpace X] (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    CompactSpace (attachSurfaceTriangle X g) := by
  have hc : Continuous (Sum.elim (pushout.inl boundaryι g) (pushout.inr boundaryι g)) :=
    continuous_sum_dom.mpr ⟨(pushout.inl boundaryι g).hom.continuous,
      (pushout.inr boundaryι g).hom.continuous⟩
  apply Function.Surjective.compactSpace hc
  intro p
  rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective
    (attachSurfaceTriangle_isPushout X g) p with ⟨d, hd⟩ | ⟨x, hx⟩
  · exact ⟨Sum.inl d, hd⟩
  · exact ⟨Sum.inr x, hx⟩

/-- The original space is retained as a closed embedded subspace of the attachment. -/
theorem attachSurfaceTriangle_core_isClosedEmbedding
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    IsClosedEmbedding (pushout.inr boundaryι g) :=
  DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr
    (attachSurfaceTriangle_isPushout X g) isClosedEmbedding_boundaryι

/-- The disk interior embeds openly in the actual attached space. -/
theorem attachSurfaceTriangle_interior_isOpenEmbedding
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X) :
    IsOpenEmbedding (DifferentialGeometry.TopCat.Pushout.inlComplement
      (f := boundaryι) (r := pushout.inl boundaryι g)) :=
  DifferentialGeometry.TopCat.Pushout.isOpenEmbedding_inlComplement
    (attachSurfaceTriangle_isPushout X g) isClosedEmbedding_boundaryι

/-- The constructed attachment has finite homology and increases Euler
characteristic by one. This supplies existence rather than assuming a pushout. -/
theorem finiteHomologyType_euler_attachSurfaceTriangle
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (hX : finiteHomologyType ℚ X) :
    finiteHomologyType ℚ (attachSurfaceTriangle X g) ∧
      eulerChar ℚ (attachSurfaceTriangle X g) = eulerChar ℚ X + 1 :=
  triangular_disk_attachment_euler (attachSurfaceTriangle_isPushout X g) hX

end MCWDClassification
#print axioms MCWDClassification.attachSurfaceTriangle
#print axioms MCWDClassification.attachSurfaceTriangle_isPushout
#print axioms MCWDClassification.compactSpace_attachSurfaceTriangle
#print axioms MCWDClassification.attachSurfaceTriangle_core_isClosedEmbedding
#print axioms MCWDClassification.attachSurfaceTriangle_interior_isOpenEmbedding
#print axioms MCWDClassification.finiteHomologyType_euler_attachSurfaceTriangle
