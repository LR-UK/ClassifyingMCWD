module
public import MCWDClassification.SurfaceTriangleDiskLocalExtension
public import MCWDClassification.SurfaceFiniteBoundaryCircleSeamCharts
public import MCWDClassification.SurfaceBoundaryRectangles
public import MCWDClassification.SurfaceFiniteAttachmentOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- Construct the prescribed cap extension at a disjoint finite stage.
The rectangle and circle coordinates are supplied by the existing
geometric construction, not assumed as extra local extension data. -/
theorem exists_local_extension_at_disjoint_finite_stage_seam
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
    ∃ κ : OpenPartialHomeomorph ℂ (attachSurfaceTriangle Y g),
      (surfaceTriangleBoundaryCircleHomeomorph p : ℂ) ∈ κ.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source →
        κ v.val = pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1,
        pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v) ∈ κ.target →
          v.val ∈ κ.source) := by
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
  exact exists_local_extension_at_actual_triangle_seam S C hCf j q hS ang has' hav'
    a ha hrect' Y i steps.isClosedEmbedding hopen g hmap p hpang

/-- Every point of the actual new cap rim has a prescribed local extension,
using only the finite geometric boundary data. -/
theorem exists_local_extension_at_new_finite_boundary_circle
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = frontier S)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (C : Set X) (hC : C ∈ J)
    (Y : TopCat) [T2Space Y] (i : TopCat.of (closure S) ⟶ Y)
    (L : List (Set (closure S))) (steps : JordanTriangleAttachments (TopCat.of (closure S)) Y i L)
    (hprior : ∀ D ∈ L, ∃ E ∈ J, C ≠ E ∧ D = (Subtype.val : closure S → X) ⁻¹' E)
    (g : TopCat.of (boundary (Fin 3)) ⟶ Y) (hg : IsClosedEmbedding g)
    (himage : range g = i '' ((Subtype.val : closure S → X) ⁻¹' C))
    (t0 : boundary (Fin 3)) :
    ∃ κ : OpenPartialHomeomorph ℂ (attachSurfaceTriangle Y g),
      (surfaceTriangleBoundaryCircleHomeomorph t0 : ℂ) ∈ κ.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source →
        κ v.val = pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1,
        pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v) ∈ κ.target →
          v.val ∈ κ.source) := by
  have hsub : ∀ E ∈ J, E ⊆ frontier S := by
    intro E hE x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨E,mem_iUnion.mpr ⟨hE,hx⟩⟩
  have hCf : C ⊆ frontier S := hsub C hC
  let C0 := (Subtype.val : closure S → X) ⁻¹' C
  let ec : C0 ≃ₜ C := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,frontier_subset_closure (hCf x.property)⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨j0,hmap0⟩ := exists_circle_parametrization_of_actual_attachment
    i steps.isClosedEmbedding.isEmbedding C0 g hg.isEmbedding himage
  let p : closure S := (j0 (surfaceTriangleBoundaryCircleHomeomorph t0)).val
  have hpC : p.val ∈ C := (j0 (surfaceTriangleBoundaryCircleHomeomorph t0)).property
  let j := j0.trans ec
  have hmap : ∀ t : boundary (Fin 3), g t =
      i ⟨(j (surfaceTriangleBoundaryCircleHomeomorph t)).val,
        frontier_subset_closure (hCf (j (surfaceTriangleBoundaryCircleHomeomorph t)).property)⟩ := by
    intro t
    rw [hmap0 t]
    apply congrArg i
    apply Subtype.ext
    rfl
  obtain ⟨q,hpq,hS,hqC⟩ := exists_halfplane_coordinate_meeting_single_boundary_circle
    S J hcover hJordan hdis hboundary C hC p.val hpC
  have hLb : ∀ D ∈ L, D ⊆ {x : closure S | x.val ∈ frontier S} := by
    intro D hD x hx
    obtain ⟨E,hE,_,rfl⟩ := hprior D hD
    exact hsub E hE hx
  have hLd : ∀ D ∈ L, Disjoint {x : closure S | x.val ∈ C} D := by
    intro D hD
    obtain ⟨E,hE,hCE,rfl⟩ := hprior D hD
    apply Set.disjoint_left.mpr
    intro x hxC hxE
    exact Set.disjoint_left.mp (hdis C hC E hE hCE) hxC hxE
  let t := surfaceTriangleBoundaryCircleHomeomorph.symm (j0.symm ⟨p,hpC⟩)
  have ht0 : j0 (surfaceTriangleBoundaryCircleHomeomorph t) = ⟨p,hpC⟩ := by
    simp only [t,Homeomorph.apply_symm_apply]
  have htp : (j (surfaceTriangleBoundaryCircleHomeomorph t)).val = p.val := by
    change (ec (j0 (surfaceTriangleBoundaryCircleHomeomorph t))).val = p.val
    rw [ht0]
    rfl
  have htt0 : t = t0 := by
    change surfaceTriangleBoundaryCircleHomeomorph.symm
      (j0.symm (j0 (surfaceTriangleBoundaryCircleHomeomorph t0))) = t0
    rw [j0.symm_apply_apply,surfaceTriangleBoundaryCircleHomeomorph.symm_apply_apply]
  simpa only [htt0] using
    (exists_local_extension_at_disjoint_finite_stage_seam S C hCf j q hS hqC
      Y i L steps hLb hLd g hmap t (by rw [htp]; exact hpq))

end MCWDClassification
#print axioms MCWDClassification.exists_local_extension_at_disjoint_finite_stage_seam

#print axioms MCWDClassification.exists_local_extension_at_new_finite_boundary_circle
