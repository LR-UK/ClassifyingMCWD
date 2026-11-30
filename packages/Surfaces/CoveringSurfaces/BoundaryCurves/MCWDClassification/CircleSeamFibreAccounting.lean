module
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.ENNReal.Basic
@[expose] public section
noncomputable section
open Set Metric Function
open scoped ENNReal
namespace MCWDClassification

/-- The ORIGINAL open angular fundamental interval covers exactly the
source circle except its one seam point. No seam neighbourhood is removed. -/
theorem circleMap_image_open_fundamental_interval (c : ℂ) {R : ℝ} (hR : 0 < R) :
    circleMap c R '' Ioo (-Real.pi) Real.pi =
      sphere c R \ {circleMap c R Real.pi} := by
  have hcover : circleMap c R '' Ioc (-Real.pi) Real.pi = sphere c R := by
    have h := (periodic_circleMap c R).image_Ioc Real.two_pi_pos (-Real.pi)
    rw [range_circleMap, abs_of_pos hR] at h
    convert h using 1; congr 2; ring
  have hi : InjOn (circleMap c R) (Ioc (-Real.pi) Real.pi) := by
    have h := injOn_circleMap_of_abs_sub_le (c := c) hR.ne'
      (a := -Real.pi) (b := Real.pi) (by rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith)
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simpa only [Set.uIoc_of_le hle] using h
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨circleMap_mem_sphere c hR.le t,?_⟩
    intro hz
    have heq : t = Real.pi := hi ⟨ht.1,ht.2.le⟩
      ⟨by linarith [Real.pi_pos],le_rfl⟩ (mem_singleton_iff.mp hz)
    exact (ne_of_lt ht.2) heq
  · rintro ⟨hz,hzseam⟩
    obtain ⟨t,ht,rfl⟩ := hcover ▸ hz
    refine ⟨t,⟨ht.1,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
    intro h
    exact hzseam (mem_singleton_iff.mpr (congrArg (circleMap c R) h))

/-- Away from the ONE physical seam image, the full relative circle fibre
is exactly the actual source-point fibre represented in the original open
angular interval. The physical fibre retains every distinct source point. -/
theorem circle_relative_fibre_eq_open_angular_fibre
    (c : ℂ) {R : ℝ} (hR : 0 < R) (F : ℂ → ℂ) (K : Set ℂ)
    (hK : K ⊆ sphere c R) (y : ℂ) (hy : y ≠ F (circleMap c R Real.pi)) :
    {z ∈ K | F z = y} =
      {z ∈ circleMap c R '' (circleMap c R ⁻¹' K ∩ Ioo (-Real.pi) Real.pi) | F z = y} := by
  ext z
  constructor
  · rintro ⟨hzK,hzy⟩
    have hzseam : z ≠ circleMap c R Real.pi := by
      intro heq
      exact hy (by rw [← hzy,heq])
    have hzim : z ∈ circleMap c R '' Ioo (-Real.pi) Real.pi := by
      rw [circleMap_image_open_fundamental_interval c hR]
      exact ⟨hK hzK,hzseam⟩
    obtain ⟨t,ht,rfl⟩ := hzim
    exact ⟨⟨t,⟨hzK,ht⟩,rfl⟩,hzy⟩
  · rintro ⟨⟨t,ht,rfl⟩,hzy⟩
    exact ⟨ht.1,hzy⟩

/-- The finite named actual boundary fibre and its ENNReal cardinal use the
same count; this adapter changes no multiplicity or source labels. -/
theorem finite_named_fibre_card_toENNReal {K : Set ℂ} (hK : K.Finite) :
    letI := hK.fintype
    (Fintype.card K : ℝ≥0∞) = (K.encard : ℝ≥0∞) := by
  let := hK.fintype
  exact congrArg (fun m : ℕ∞ => (m : ℝ≥0∞)) (Set.coe_fintypeCard K)

end MCWDClassification


