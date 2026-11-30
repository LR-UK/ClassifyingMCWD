module
public import MCWDClassification.SurfaceTriangleBoundaryDetection
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- Rescale only the normal coordinate, retaining the boundary's
imaginary coordinate exactly. -/
def complexHorizontalScaleHomeomorph (a : ℝ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    (((Homeomorph.mulLeft₀ a ha).prodCongr (Homeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)

/-- The horizontal coordinate is multiplied by the prescribed factor. -/
theorem complexHorizontalScaleHomeomorph_re (a : ℝ) (ha : a ≠ 0) (z : ℂ) :
    (complexHorizontalScaleHomeomorph a ha z).re = a * z.re := rfl

/-- The angular coordinate is unchanged. -/
theorem complexHorizontalScaleHomeomorph_im (a : ℝ) (ha : a ≠ 0) (z : ℂ) :
    (complexHorizontalScaleHomeomorph a ha z).im = z.im := rfl

/-- The actual lower half-strip rescaled to any positive chosen width. -/
def lowerHalfStripScaleHomeomorph (I : Set ℝ) (a : ℝ) (ha : 0 < a) :
    {z : ℂ | -1 < z.re ∧ z.re ≤ 0 ∧ z.im ∈ I} ≃ₜ
      {z : ℂ | -a < z.re ∧ z.re ≤ 0 ∧ z.im ∈ I} :=
  (complexHorizontalScaleHomeomorph a ha.ne').subtype (fun z => by
    change (-1 < z.re ∧ z.re ≤ 0 ∧ z.im ∈ I) ↔
      (-a < a * z.re ∧ a * z.re ≤ 0 ∧ z.im ∈ I)
    constructor
    · rintro ⟨hl,hr,hi⟩
      exact ⟨by simpa only [mul_neg_one] using (mul_lt_mul_iff_right₀ ha).mpr hl,
        by simpa only [mul_zero] using (mul_le_mul_iff_right₀ ha).mpr hr,hi⟩
    · rintro ⟨hl,hr,hi⟩
      exact ⟨(mul_lt_mul_iff_right₀ ha).mp (by simpa only [mul_neg_one] using hl),
        (mul_le_mul_iff_right₀ ha).mp (by simpa only [mul_zero] using hr),hi⟩)

/-- The cap coordinates on the actual triangle, with a width chosen to
fit the given core chart. -/
def triangleArcScaledHalfStripHomeomorph
    (e : OpenPartialHomeomorph Circle ℝ) (a : ℝ) (ha : 0 < a) :
    triangleArcPatch e ≃ₜ {z : ℂ | -a < z.re ∧ z.re ≤ 0 ∧ z.im ∈ e.target} :=
  (triangleArcHalfStripHomeomorph e).trans (lowerHalfStripScaleHomeomorph e.target a ha)

/-- Scaling preserves exact agreement with the original circle coordinate. -/
theorem triangleArcScaledHalfStripHomeomorph_boundary
    (e : OpenPartialHomeomorph Circle ℝ) (a : ℝ) (ha : 0 < a)
    (p : boundary (Fin 3)) (hp : surfaceTriangleBoundaryCircleHomeomorph p ∈ e.source) :
    (triangleArcScaledHalfStripHomeomorph e a ha
      ⟨p.val,(boundary_mem_triangleArcPatch_iff e p).mpr hp⟩).val =
        Complex.mk 0 (e (surfaceTriangleBoundaryCircleHomeomorph p)) := by
  apply Complex.ext
  · change a * (triangleArcHalfStripHomeomorph e
      ⟨p.val,(boundary_mem_triangleArcPatch_iff e p).mpr hp⟩).val.re = 0
    rw [triangleArcHalfStripHomeomorph_boundary e p hp]
    exact mul_zero a
  · change (triangleArcHalfStripHomeomorph e
      ⟨p.val,(boundary_mem_triangleArcPatch_iff e p).mpr hp⟩).val.im = _
    rw [triangleArcHalfStripHomeomorph_boundary e p hp]

/-- The scaled normal coordinate still detects the actual triangle boundary. -/
theorem triangleArcScaledHalfStripHomeomorph_re_eq_zero_iff
    (e : OpenPartialHomeomorph Circle ℝ) (a : ℝ) (ha : 0 < a)
    (x : triangleArcPatch e) :
    (triangleArcScaledHalfStripHomeomorph e a ha x).val.re = 0 ↔
      x.val ∈ boundary (Fin 3) := by
  change a * (triangleArcHalfStripHomeomorph e x).val.re = 0 ↔ _
  rw [mul_eq_zero]
  simpa only [ha.ne',false_or] using triangleArcHalfStripHomeomorph_re_eq_zero_iff e x

end MCWDClassification
#print axioms MCWDClassification.complexHorizontalScaleHomeomorph
#print axioms MCWDClassification.complexHorizontalScaleHomeomorph_re
#print axioms MCWDClassification.complexHorizontalScaleHomeomorph_im
#print axioms MCWDClassification.lowerHalfStripScaleHomeomorph
#print axioms MCWDClassification.triangleArcScaledHalfStripHomeomorph
#print axioms MCWDClassification.triangleArcScaledHalfStripHomeomorph_boundary
#print axioms MCWDClassification.triangleArcScaledHalfStripHomeomorph_re_eq_zero_iff
