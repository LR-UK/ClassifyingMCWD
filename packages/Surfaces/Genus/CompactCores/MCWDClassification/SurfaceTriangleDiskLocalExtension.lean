module
public import MCWDClassification.SurfacePrescribedDiskLocalExtension
public import MCWDClassification.SurfaceActualTriangleSeamCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The scaled triangle coordinate is precisely the scaled coordinate
of its original whole-disk parametrization. -/
theorem triangleArcScaledHalfStripHomeomorph_disk_value
    (ang : OpenPartialHomeomorph Circle ℝ) (a : ℝ) (ha : 0 < a)
    (t : triangleArcPatch ang) :
    (triangleArcScaledHalfStripHomeomorph ang a ha t).val =
      complexHorizontalScaleHomeomorph a ha.ne'
        (diskArcHalfStripHomeomorph ang ⟨surfaceTriangleDiskHomeomorph t.val,t.property⟩).val := rfl

/-- Exact triangle-side seam data extends the prescribed whole-cap
parametrization across its boundary, preserving the full reverse
membership test used by the existing shrinking argument. -/
theorem exists_local_extension_of_exact_triangle_coordinate
    {Y : Type*} [TopologicalSpace Y]
    (r : coordinateSet ℝ (Fin 3) → Y) (e : OpenPartialHomeomorph Y ℂ)
    (ang : OpenPartialHomeomorph Circle ℝ)
    (p : Circle) (hp : p ∈ ang.source) (a : ℝ) (ha : 0 < a)
    (hpre : r ⁻¹' e.source = triangleArcPatch ang)
    (hval : ∀ t : triangleArcPatch ang, e (r t.val) =
      (triangleArcScaledHalfStripHomeomorph ang a ha t).val) :
    ∃ κ : OpenPartialHomeomorph ℂ Y,
      (p : ℂ) ∈ κ.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source →
        κ v.val = r (surfaceTriangleDiskHomeomorph.symm v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1,
        r (surfaceTriangleDiskHomeomorph.symm v) ∈ κ.target → v.val ∈ κ.source) := by
  let d : Metric.closedBall (0 : ℂ) 1 → Y := r ∘ surfaceTriangleDiskHomeomorph.symm
  have hpreD : d ⁻¹' e.source = diskArcPatch ang := by
    ext v
    change r (surfaceTriangleDiskHomeomorph.symm v) ∈ e.source ↔ v ∈ diskArcPatch ang
    have hm := Set.ext_iff.mp hpre (surfaceTriangleDiskHomeomorph.symm v)
    change r (surfaceTriangleDiskHomeomorph.symm v) ∈ e.source ↔
      surfaceTriangleDiskHomeomorph.symm v ∈ triangleArcPatch ang at hm
    rw [hm]
    change surfaceTriangleDiskHomeomorph (surfaceTriangleDiskHomeomorph.symm v) ∈
      diskArcPatch ang ↔ v ∈ diskArcPatch ang
    rw [surfaceTriangleDiskHomeomorph.apply_symm_apply]
  have hvalD : ∀ z : diskArcPatch ang, e (d z.val) =
      complexHorizontalScaleHomeomorph a ha.ne' (diskArcHalfStripHomeomorph ang z).val := by
    intro z
    have ht : surfaceTriangleDiskHomeomorph.symm z.val ∈ triangleArcPatch ang := by
      change surfaceTriangleDiskHomeomorph (surfaceTriangleDiskHomeomorph.symm z.val) ∈ diskArcPatch ang
      rw [surfaceTriangleDiskHomeomorph.apply_symm_apply]
      exact z.property
    let t : triangleArcPatch ang := ⟨surfaceTriangleDiskHomeomorph.symm z.val,ht⟩
    have htz : (⟨surfaceTriangleDiskHomeomorph t.val,t.property⟩ : diskArcPatch ang) = z :=
      Subtype.ext (surfaceTriangleDiskHomeomorph.apply_symm_apply z.val)
    change e (r t.val) = _
    rw [hval t,triangleArcScaledHalfStripHomeomorph_disk_value,htz]
  exact exists_local_extension_of_exact_disk_coordinate d e ang p hp a ha hpreD hvalD

/-- Apply the retained exact seam construction to the actual attached cap. -/
theorem exists_local_extension_at_actual_triangle_seam
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S C : Set X) (hCf : C ⊆ frontier S) (j : Circle ≃ₜ C)
    (q : OpenPartialHomeomorph X ℂ)
    (hS : ∀ x ∈ q.source, x ∈ S ↔ 0 < (q x).re)
    (ang : OpenPartialHomeomorph Circle ℝ)
    (has : ang.source = boundaryCircleAngularPatch C j q ang.target)
    (hav : ∀ t ∈ ang.source, ang t = (q (j t).val).im)
    (a : ℝ) (ha : 0 < a)
    (hrect : surfaceSeamRectangle ang.target a ⊆ q.target)
    (Y : TopCat) [T2Space Y] (i : TopCat.of (closure S) ⟶ Y)
    (hi : IsClosedEmbedding i)
    (hopen : IsOpen (i '' coreHalfRectanglePatch S q ang.target a))
    (g : TopCat.of (boundary (Fin 3)) ⟶ Y)
    (hmap : ∀ p : boundary (Fin 3), g p =
      i ⟨(j (surfaceTriangleBoundaryCircleHomeomorph p)).val,
        frontier_subset_closure (hCf (j (surfaceTriangleBoundaryCircleHomeomorph p)).property)⟩)
    (p : boundary (Fin 3)) (hp : surfaceTriangleBoundaryCircleHomeomorph p ∈ ang.source) :
    ∃ κ : OpenPartialHomeomorph ℂ (attachSurfaceTriangle Y g),
      (surfaceTriangleBoundaryCircleHomeomorph p : ℂ) ∈ κ.source ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source →
        κ v.val = pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v)) ∧
      (∀ v : Metric.closedBall (0 : ℂ) 1,
        pushout.inl boundaryι g (surfaceTriangleDiskHomeomorph.symm v) ∈ κ.target →
          v.val ∈ κ.source) := by
  obtain ⟨e,_hepoint,_heS,_heT,hepre,heval⟩ :=
    exists_exact_chart_at_actual_triangle_seam S C hCf j q hS ang has hav a ha hrect
      Y i hi hopen g hmap p hp
  exact exists_local_extension_of_exact_triangle_coordinate
    (pushout.inl boundaryι g) e ang (surfaceTriangleBoundaryCircleHomeomorph p) hp a ha
    hepre heval

end MCWDClassification
#print axioms MCWDClassification.triangleArcScaledHalfStripHomeomorph_disk_value
#print axioms MCWDClassification.exists_local_extension_of_exact_triangle_coordinate

#print axioms MCWDClassification.exists_local_extension_at_actual_triangle_seam
