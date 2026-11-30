module
public import MCWDClassification.SurfaceAttachmentChartTransport
public import MCWDClassification.SurfaceTriangleBoundaryDetection
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Geometry.Manifold.ChartedSpace

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The original open interior has actual planar charts inside its
closed core, independent of all later cap attachments. -/
theorem exists_chart_at_core_interior
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S) (p : closure S) (hp : p.val ∈ S) :
    ∃ e : OpenPartialHomeomorph (closure S) ℂ, p ∈ e.source := by
  let ps : S := ⟨p.val,hp⟩
  let j : S → closure S := fun x => ⟨x.val,subset_closure x.property⟩
  have hj : IsEmbedding j :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hrange : range j = (Subtype.val : closure S → X) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact s.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,rfl⟩
  have hjopen : IsOpenEmbedding j := ⟨hj,by
    rw [hrange]
    exact hS.preimage continuous_subtype_val⟩
  let q := (chartAt ℂ p.val).subtypeRestr (s := (⟨S,hS⟩ : TopologicalSpace.Opens X)) ⟨ps⟩
  have hpq : ps ∈ q.source := by
    simpa only [q,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using
      mem_chart_source ℂ p.val
  exact exists_chart_at_embedded_open_patch j hj q
    (hjopen.isOpenMap q.source q.open_source) ps hpq

/-- The actual triangular disk interior is homeomorphic to the open
complex unit disk, by restriction of the same whole-cap homeomorphism. -/
def triangleInteriorOpenDiskHomeomorph :
    {x : coordinateSet ℝ (Fin 3) | x ∉ range (boundaryι (I := Fin 3))} ≃ₜ
      Metric.ball (0 : ℂ) 1 := by
  let D := {x : coordinateSet ℝ (Fin 3) | x ∉ range (boundaryι (I := Fin 3))}
  have hnorm (x : D) : ‖(surfaceTriangleDiskHomeomorph x.val).val‖ < 1 := by
    have hle : ‖(surfaceTriangleDiskHomeomorph x.val).val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using
        (surfaceTriangleDiskHomeomorph x.val).property
    have hne : ‖(surfaceTriangleDiskHomeomorph x.val).val‖ ≠ 1 := by
      intro h
      have hb := (surfaceTriangleDiskHomeomorph_norm_eq_one_iff x.val).mp h
      exact x.property ⟨⟨x.val,hb⟩,rfl⟩
    exact lt_of_le_of_ne hle hne
  let cl (y : Metric.ball (0 : ℂ) 1) : Metric.closedBall (0 : ℂ) 1 :=
    ⟨y.val,Metric.ball_subset_closedBall y.property⟩
  have hinv (y : Metric.ball (0 : ℂ) 1) :
      surfaceTriangleDiskHomeomorph.symm (cl y) ∉ range (boundaryι (I := Fin 3)) := by
    rintro ⟨p,hp⟩
    have hb : surfaceTriangleDiskHomeomorph.symm (cl y) ∈ boundary (Fin 3) :=
      hp ▸ p.property
    have hn := (surfaceTriangleDiskHomeomorph_norm_eq_one_iff _).mpr hb
    rw [surfaceTriangleDiskHomeomorph.apply_symm_apply] at hn
    have hy : ‖y.val‖ < 1 := by
      simpa only [Metric.mem_ball,dist_zero_right] using y.property
    exact (ne_of_lt hy) hn
  exact {
    toFun := fun x => ⟨(surfaceTriangleDiskHomeomorph x.val).val,by
      simpa only [Metric.mem_ball,dist_zero_right] using hnorm x⟩
    invFun := fun y => ⟨surfaceTriangleDiskHomeomorph.symm (cl y),hinv y⟩
    left_inv := fun x => Subtype.ext (surfaceTriangleDiskHomeomorph.symm_apply_apply x.val)
    right_inv := by
      intro y
      apply Subtype.ext
      change (surfaceTriangleDiskHomeomorph (surfaceTriangleDiskHomeomorph.symm (cl y))).val = y.val
      exact congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => z.val)
        (surfaceTriangleDiskHomeomorph.apply_symm_apply (cl y))
    continuous_toFun := by
      exact (continuous_subtype_val.comp
        (surfaceTriangleDiskHomeomorph.continuous.comp continuous_subtype_val)).subtype_mk
        (fun x => by
          change (surfaceTriangleDiskHomeomorph x.val).val ∈ Metric.ball (0 : ℂ) 1
          simpa only [Metric.mem_ball,dist_zero_right] using hnorm x)
    continuous_invFun := by
      have hc : Continuous cl := continuous_subtype_val.subtype_mk
        (fun y => Metric.ball_subset_closedBall y.property)
      exact (surfaceTriangleDiskHomeomorph.symm.continuous.comp hc).subtype_mk hinv }

/-- Every point in the actual new cap interior has a planar chart in
the actual attached space. -/
theorem exists_chart_at_attached_disk_interior
    (X : TopCat) (g : TopCat.of (boundary (Fin 3)) ⟶ X)
    (p : coordinateSet ℝ (Fin 3)) (hp : p ∉ range (boundaryι (I := Fin 3))) :
    ∃ e : OpenPartialHomeomorph (attachSurfaceTriangle X g) ℂ,
      pushout.inl boundaryι g p ∈ e.source := by
  let D := {x : coordinateSet ℝ (Fin 3) | x ∉ range (boundaryι (I := Fin 3))}
  let d : D := ⟨p,hp⟩
  let f := DifferentialGeometry.TopCat.Pushout.inlComplement
    (f := boundaryι) (r := pushout.inl boundaryι g)
  have hf : IsOpenEmbedding f := attachSurfaceTriangle_interior_isOpenEmbedding X g
  let h := (Homeomorph.Set.univ D).trans triangleInteriorOpenDiskHomeomorph
  obtain ⟨q,hq,_⟩ := exists_partial_chart_of_open_region_homeomorph
    isOpen_univ Metric.isOpen_ball h (mem_univ d)
  exact exists_chart_at_embedded_open_patch f hf.isEmbedding q
    (hf.isOpenMap q.source q.open_source) d hq

end MCWDClassification
#print axioms MCWDClassification.exists_chart_at_core_interior
#print axioms MCWDClassification.triangleInteriorOpenDiskHomeomorph
#print axioms MCWDClassification.exists_chart_at_attached_disk_interior
