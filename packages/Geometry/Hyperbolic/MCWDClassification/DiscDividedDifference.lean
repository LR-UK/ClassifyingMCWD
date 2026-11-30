module
public import RiemannDynamics.Hyperbolic.DiskModel.SchwarzPick
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Set Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Holomorphic extension of the hyperbolic divided difference in the
cited Beardon–Minda proof of the disc distortion estimate.
The second point w is fixed; z is the holomorphic variable. -/
def discDividedDifference (f : ℂ → ℂ) (w z : ℂ) : ℂ :=
  dslope f w z * (1 - (starRingEnd ℂ) w * z) /
    (1 - (starRingEnd ℂ) (f w) * f z)

/-- The apparent singularity on the diagonal is removed by dslope. -/
theorem discDividedDifference_differentiableOn {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (discDividedDifference f w) (ball (0 : ℂ) 1) := by
  have hds := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hw)).2 hd
  exact (hds.mul ((differentiableOn_const (1 : ℂ)).sub
    ((differentiableOn_const ((starRingEnd ℂ) w)).mul differentiableOn_id))).div
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const ((starRingEnd ℂ) (f w))).mul hd))
      (fun z hz => RiemannDynamics.mobiusDisk_denom_ne_zero (hf hz) (hf hw))

/-- Off the diagonal, this is the quotient of the two Mobius differences. -/
theorem discDividedDifference_eq_quotient {f : ℂ → ℂ} {w z : ℂ}
    (_hw : w ∈ ball (0 : ℂ) 1) (_hz : z ∈ ball (0 : ℂ) 1) (hzw : z ≠ w) :
    discDividedDifference f w z =
      RiemannDynamics.mobiusDisk (f w) (f z) / RiemannDynamics.mobiusDisk w z := by
  unfold discDividedDifference RiemannDynamics.mobiusDisk
  rw [dslope_of_ne f hzw, slope_def_field]
  field_simp [sub_ne_zero.mpr hzw, RiemannDynamics.mobiusDisk_denom_ne_zero _hz _hw]

/-- The diagonal value is the complex hyperbolic derivative. -/
theorem discDividedDifference_self (f : ℂ → ℂ) (w : ℂ) :
    discDividedDifference f w w = deriv f w *
      (1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) / (1 - ((‖f w‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [discDividedDifference, dslope_same, RiemannDynamics.conj_mul_self_eq_normSq]

/-- The Schwarz–Pick bound away from the diagonal. -/
theorem norm_discDividedDifference_le_one_of_ne {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1)
    (hzw : z ≠ w) : ‖discDividedDifference f w z‖ ≤ 1 := by
  have hn : RiemannDynamics.mobiusDisk w z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hzw) (RiemannDynamics.mobiusDisk_denom_ne_zero hz hw)
  rw [discDividedDifference_eq_quotient hw hz hzw, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hn)).2
    (RiemannDynamics.schwarzPick_pseudo hd hf hz hw)

end MCWDClassification
