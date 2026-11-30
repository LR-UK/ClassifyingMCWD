module
public import MCWDClassification.PolygonalExtendingAnalyticLines
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace MCWDClassification
/-- A real segment in the actual complex plane has zero planar volume.
This reuses the proper-affine-subspace Haar theorem and dimension2. -/
theorem complex_segment_volume_zero (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  have hcol := (collinear_pair ℝ a b).finrank_le_one
  have hspan : affineSpan ℝ ({a,b} : Set ℂ) ≠ ⊤ := by
    intro heq
    have hv : vectorSpan ℝ ({a,b} : Set ℂ) = ⊤ := by
      rw [←direction_affineSpan,heq,AffineSubspace.direction_top]
    rw [hv,finrank_top,Complex.finrank_real_complex] at hcol
    omega
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume _ hspan)
  calc
    segment ℝ a b ⊆ affineSpan ℝ (segment ℝ a b) := subset_affineSpan ℝ _
    _ = affineSpan ℝ ({a,b} : Set ℂ) := by rw [←convexHull_pair,affineSpan_convexHull]

/-- The fixed standard complex transport of a genuine finite polygonal
carrier is planar-null. No nullity of a topological Jordan curve is used. -/
theorem complex_plane_polygonal_volume_zero {A : Set ℂ}
    (hA : Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A)) :
    volume A = 0 := by
  obtain ⟨vs,hvs⟩ := hA
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hp : ∀ vs : List Schoenflies.Plane,volume (H ⁻¹' Schoenflies.poly vs) = 0 := by
    intro vs
    induction vs with
    | nil => simp only [Schoenflies.poly_nil,preimage_empty,measure_empty]
    | cons a vs ih =>
      cases vs with
      | nil =>
        have heq : H ⁻¹' ({a} : Set Schoenflies.Plane) = {H.symm a} := by
          ext z
          change H z = a ↔ z = H.symm a
          constructor
          · intro hz
            simpa only [H.symm_apply_apply] using congrArg H.symm hz
          · intro hz
            rw [hz,H.apply_symm_apply]
        rw [Schoenflies.poly_singleton,heq]
        exact measure_singleton _
      | cons b rest =>
        rw [Schoenflies.poly_cons_cons,preimage_union]
        apply measure_union_null
        · rw [complexPlaneHomeomorph_preimage_segment]
          exact complex_segment_volume_zero _ _
        · exact ih
  have heq : A = H ⁻¹' Schoenflies.poly vs := by rw [←hvs];exact (preimage_image_eq _ H.injective).symm
  rw [heq]
  exact hp vs

/-- The ENTIRE finite actual target polygonal network is planar-null. -/
theorem complex_finite_polygonal_network_volume_zero {ι : Type*} [Fintype ι]
    (A : ι → Set ℂ) (hA : ∀ i,Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i)) :
    volume (⋃ i,A i) = 0 :=
  measure_iUnion_null (fun i => complex_plane_polygonal_volume_zero (hA i))
end MCWDClassification
