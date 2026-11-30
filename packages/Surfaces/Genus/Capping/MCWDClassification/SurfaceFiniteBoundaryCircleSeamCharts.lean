module
public import MCWDClassification.SurfaceActualFiniteStageSeamChart
public import MCWDClassification.SurfaceAttachmentCircleParametrization

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- For an actual finite disjoint boundary-circle family, attach any one
as-yet unfilled circle. Every point on that circle has a planar chart in
the actual new stage; the chart, rectangle and parametrization are all
constructed from the given geometric boundary data. -/
theorem exists_chart_at_new_finite_boundary_circle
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
    (p : closure S) (hpC : p.val ∈ C) :
    ∃ e : OpenPartialHomeomorph (attachSurfaceTriangle Y g) ℂ,
      pushout.inr boundaryι g (i p) ∈ e.source := by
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
  have hgt : g t = i p := by
    rw [hmap0 t,ht0]
  obtain ⟨e,he⟩ := exists_chart_at_disjoint_finite_stage_seam S C hCf j q hS hqC
    Y i L steps hLb hLd g hmap t (by rw [htp]; exact hpq)
  exact ⟨e,hgt ▸ he⟩

end MCWDClassification
#print axioms MCWDClassification.exists_chart_at_new_finite_boundary_circle
