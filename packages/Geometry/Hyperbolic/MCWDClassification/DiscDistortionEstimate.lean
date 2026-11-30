module
public import MCWDClassification.DiscDividedDifferenceBound
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
open Set Function Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The maximum modulus principle makes the divided-difference bound strict
when its diagonal value has norm less than one. -/
theorem discDividedDifference_mapsTo_ball {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hstrict : ‖discDividedDifference f w w‖ < 1) :
    MapsTo (discDividedDifference f w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  apply mem_ball_zero_iff.mpr
  by_contra hnot
  have heq : ‖discDividedDifference f w z‖ = 1 :=
    le_antisymm (norm_discDividedDifference_le_one hd hf hw hz) (not_lt.mp hnot)
  have hm : IsMaxOn (norm ∘ discDividedDifference f w) (ball (0 : ℂ) 1) z := by
    intro v hv
    change ‖discDividedDifference f w v‖ ≤ ‖discDividedDifference f w z‖
    rw [heq]
    exact norm_discDividedDifference_le_one hd hf hw hv
  have hc := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (discDividedDifference_differentiableOn hd hf hw) hz hm
  have hvalue : ‖discDividedDifference f w w‖ = ‖discDividedDifference f w z‖ := hc hw
  linarith

/-- Symmetry of pseudohyperbolic distance. -/
theorem norm_mobiusDisk_swap (w z : ℂ) :
    ‖RiemannDynamics.mobiusDisk w z‖ = ‖RiemannDynamics.mobiusDisk z w‖ := by
  have hc : (starRingEnd ℂ) (1 - (starRingEnd ℂ) w * z) =
      1 - (starRingEnd ℂ) z * w := by simp [mul_comm]
  have hn : ‖1 - (starRingEnd ℂ) w * z‖ = ‖1 - (starRingEnd ℂ) z * w‖ := by
    rw [← hc, Complex.norm_conj]
  simp only [RiemannDynamics.mobiusDisk, norm_div, hn, norm_sub_rev z w]

/-- Swapping the two points preserves the divided-difference modulus. -/
theorem norm_discDividedDifference_swap (f : ℂ → ℂ) {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖discDividedDifference f w z‖ = ‖discDividedDifference f z w‖ := by
  by_cases hzw : z = w
  · subst z; rfl
  · rw [discDividedDifference_eq_quotient hw hz hzw,
      discDividedDifference_eq_quotient hz hw (Ne.symm hzw), norm_div, norm_div,
      norm_mobiusDisk_swap w z, norm_mobiusDisk_swap (f w) (f z)]

/-- The disc estimate in the cited Beardon–Minda proof (Corollary 5.7).
Strictness is explicit here; the surface noncovering hypothesis still needs
its Schwarz–Pick equality-case bridge. -/
theorem disc_distortion_distance_bound {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hws : ‖discDividedDifference f w w‖ < 1)
    (hzs : ‖discDividedDifference f z z‖ < 1) :
    RiemannDynamics.hyperbolicDistDisk (‖discDividedDifference f w w‖ : ℂ)
      (‖discDividedDifference f z z‖ : ℂ) ≤
      2 * RiemannDynamics.hyperbolicDistDisk w z := by
  have hwm := discDividedDifference_mapsTo_ball hd hf hw hws
  have hzm := discDividedDifference_mapsTo_ball hd hf hz hzs
  have hA : (‖discDividedDifference f w w‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hws
  have hB : (‖discDividedDifference f w z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hwm hz
  have hC : (‖discDividedDifference f z z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using hzs
  have hleft := (disc_distance_norm_le (discDividedDifference f w w)
    (discDividedDifference f w z)).trans
    (RiemannDynamics.schwarzPick (discDividedDifference_differentiableOn hd hf hw) hwm hw hz)
  have hright := (disc_distance_norm_le (discDividedDifference f z w)
    (discDividedDifference f z z)).trans
    (RiemannDynamics.schwarzPick (discDividedDifference_differentiableOn hd hf hz) hzm hw hz)
  rw [← norm_discDividedDifference_swap f hw hz] at hright
  have ht := RiemannDynamics.hyperbolicDistDisk_triangle hA hB hC
  linarith

end MCWDClassification

