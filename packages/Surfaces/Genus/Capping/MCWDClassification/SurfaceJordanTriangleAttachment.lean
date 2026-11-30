module
public import MCWDClassification.SurfaceTriangleAttachmentTopology
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.NormedBall
public import TauCeti.Topology.JordanCurve.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- Real coordinates identifying the two-dimensional coordinate plane with ℂ. -/
def triangleComplexCoordinateEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv.trans Complex.equivRealProdCLM.symm

/-- The triangle is an actual closed disk, via the pinned convex-body homeomorphism. -/
def surfaceTriangleDiskHomeomorph :
    coordinateSet ℝ (Fin 3) ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
  stdSimplexNormedBallHomeomorph triangleComplexCoordinateEquiv

/-- The boundary uses the restriction of the same triangle-to-disk homeomorphism. -/
def surfaceTriangleBoundaryCircleHomeomorph : boundary (Fin 3) ≃ₜ Circle :=
  (stdSimplexNormedBoundarySphereHomeomorph triangleComplexCoordinateEquiv).trans
    (Homeomorph.refl _)

/-- Compatibility of the whole-disk and boundary parametrizations. -/
theorem surfaceTriangleBoundaryCircleHomeomorph_val (x : boundary (Fin 3)) :
    (surfaceTriangleBoundaryCircleHomeomorph x : ℂ) =
      (surfaceTriangleDiskHomeomorph x.val : ℂ) :=
  stdSimplexNormedBoundarySphereHomeomorph_val triangleComplexCoordinateEquiv x

/-- Parametrize an actual recognized Jordan circle by the triangle boundary,
retaining a closed embedding and the exact original circle as its image. -/
theorem exists_jordan_triangle_attachment_map
    (X : TopCat) [T2Space X] (C : Set X) (hC : TauCeti.IsJordanCurve C) :
    ∃ g : TopCat.of (boundary (Fin 3)) ⟶ X,
      IsClosedEmbedding g ∧ range g = C := by
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let u : boundary (Fin 3) ≃ₜ C :=
    surfaceTriangleBoundaryCircleHomeomorph.trans e.symm
  let g : TopCat.of (boundary (Fin 3)) ⟶ X :=
    TopCat.ofHom ⟨fun x => (u x).val, continuous_subtype_val.comp u.continuous⟩
  refine ⟨g, ?_, ?_⟩
  · exact hC.isClosed.isClosedEmbedding_subtypeVal.comp u.isClosedEmbedding
  · ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (u a).property
    · intro hx
      refine ⟨u.symm ⟨x,hx⟩, ?_⟩
      exact congrArg Subtype.val (u.apply_symm_apply ⟨x,hx⟩)

/-- Construct a compact connected Hausdorff disk attachment on the actual
specified Jordan circle, with the Euler increment and finite homology proved.
The boundaryless manifold and genus certificates remain separate obligations. -/
theorem exists_compact_triangle_attachment_on_jordan_curve
    (X : TopCat) [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (C : Set X) (hC : TauCeti.IsJordanCurve C) (hX : finiteHomologyType ℚ X) :
    ∃ g : TopCat.of (boundary (Fin 3)) ⟶ X,
      range g = C ∧ IsClosedEmbedding g ∧
      CompactSpace (attachSurfaceTriangle X g) ∧
      T2Space (attachSurfaceTriangle X g) ∧
      ConnectedSpace (attachSurfaceTriangle X g) ∧
      IsClosedEmbedding (pushout.inr boundaryι g) ∧
      IsClosedEmbedding (pushout.inl boundaryι g) ∧
      finiteHomologyType ℚ (attachSurfaceTriangle X g) ∧
      eulerChar ℚ (attachSurfaceTriangle X g) = eulerChar ℚ X + 1 := by
  obtain ⟨g,hg,hrange⟩ := exists_jordan_triangle_attachment_map X C hC
  exact ⟨g,hrange,hg,compactSpace_attachSurfaceTriangle X g,
    attachSurfaceTriangle_t2Space X g hg.injective,
    connectedSpace_attachSurfaceTriangle X g,
    attachSurfaceTriangle_core_isClosedEmbedding X g,
    attachSurfaceTriangle_disk_isClosedEmbedding X g hg.injective,
    finiteHomologyType_euler_attachSurfaceTriangle X g hX⟩

end MCWDClassification
#print axioms MCWDClassification.triangleComplexCoordinateEquiv
#print axioms MCWDClassification.surfaceTriangleDiskHomeomorph
#print axioms MCWDClassification.surfaceTriangleBoundaryCircleHomeomorph
#print axioms MCWDClassification.surfaceTriangleBoundaryCircleHomeomorph_val
#print axioms MCWDClassification.exists_jordan_triangle_attachment_map
#print axioms MCWDClassification.exists_compact_triangle_attachment_on_jordan_curve
