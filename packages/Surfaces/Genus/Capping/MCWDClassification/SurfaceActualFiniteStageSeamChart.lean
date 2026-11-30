module
public import MCWDClassification.SurfaceActualTriangleSeamChart
public import MCWDClassification.SurfaceBoundaryRectangles
public import MCWDClassification.SurfaceFiniteAttachmentOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- At any actual finite filling stage, an unfilled disjoint boundary
circle admits the constructed seam chart. The matching rectangle and
angular coordinates are conclusions of the construction, not premises. -/
theorem exists_chart_at_disjoint_finite_stage_seam
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S C : Set X) (hCf : C ⊆ frontier S) (j : Circle ≃ₜ C)
    (q : OpenPartialHomeomorph X ℂ)
    (hS : ∀ x ∈ q.source, x ∈ S ↔ 0 < (q x).re)
    (hC : ∀ x ∈ q.source, x ∈ frontier S ↔ x ∈ C)
    (Y : TopCat) [T2Space Y] (i : TopCat.of (closure S) ⟶ Y)
    (L : List (Set (closure S))) (steps : JordanTriangleAttachments (TopCat.of (closure S)) Y i L)
    (hLboundary : ∀ D ∈ L, D ⊆ {x : closure S | x.val ∈ frontier S})
    (hdis : ∀ D ∈ L, Disjoint {x : closure S | x.val ∈ C} D)
    (g : TopCat.of (boundary (Fin 3)) ⟶ Y)
    (hmap : ∀ p : boundary (Fin 3), g p =
      i ⟨(j (surfaceTriangleBoundaryCircleHomeomorph p)).val,
        frontier_subset_closure (hCf (j (surfaceTriangleBoundaryCircleHomeomorph p)).property)⟩)
    (p : boundary (Fin 3))
    (hp : (j (surfaceTriangleBoundaryCircleHomeomorph p)).val ∈ q.source) :
    ∃ e : OpenPartialHomeomorph (attachSurfaceTriangle Y g) ℂ,
      pushout.inr boundaryι g (g p) ∈ e.source := by
  obtain ⟨a,ha,I,hI,hpI,hrect⟩ := exists_boundary_circle_rectangle S C q hS hC
    (j (surfaceTriangleBoundaryCircleHomeomorph p)).val hp
    (j (surfaceTriangleBoundaryCircleHomeomorph p)).property
  have haxis : ∀ y ∈ I, Complex.mk 0 y ∈ q.target := by
    intro y hy
    exact hrect ⟨neg_neg_of_pos ha,ha,hy⟩
  let t : boundaryCircleAngularPatch C j q I :=
    ⟨surfaceTriangleBoundaryCircleHomeomorph p,hp,hpI⟩
  obtain ⟨ang,has,hat,hav⟩ :=
    exists_boundaryCircleAngularCoordinate S C j q I hI hS hC haxis t
  have has' : ang.source = boundaryCircleAngularPatch C j q ang.target := by
    simpa only [hat] using has
  have hav' : ∀ s ∈ ang.source, ang s = (q (j s).val).im := by
    intro s hs
    apply hav s
    rwa [← has]
  have hrect' : surfaceSeamRectangle ang.target a ⊆ q.target := by
    simpa only [surfaceSeamRectangle,hat] using hrect
  have hopen : IsOpen (i '' coreHalfRectanglePatch S q ang.target a) := by
    apply steps.isOpen_image_of_disjoint
      (coreHalfRectanglePatch S q ang.target a)
      (isOpen_coreHalfRectanglePatch S q ang.target a ang.open_target)
    intro D hD
    apply Set.disjoint_left.mpr
    intro x hx hxD
    have hxf : x.val ∈ frontier S := hLboundary D hD hxD
    have hxC : x.val ∈ C := (hC _ hx.1).mp hxf
    exact Set.disjoint_left.mp (hdis D hD) hxC hxD
  have hpang : surfaceTriangleBoundaryCircleHomeomorph p ∈ ang.source := by
    rw [has]
    exact t.property
  exact exists_chart_at_actual_triangle_seam S C hCf j q hS ang has' hav'
    a ha hrect' Y i steps.isClosedEmbedding hopen g hmap p hpang

end MCWDClassification
#print axioms MCWDClassification.exists_chart_at_disjoint_finite_stage_seam
