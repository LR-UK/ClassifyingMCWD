module
public import MCWDClassification.BolschReciprocalPowerIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace MCWDClassification

/-- Bolsch's fixed-anchor primitive of the derivative of the monotone area.
It is increasing even when the area function has a singular monotone part. -/
theorem bolsch_derivative_primitive_monotone {I : ℝ → ℝ} (hI : Monotone I) (R : ℝ) :
    Monotone (fun r => ∫ t in R..r, deriv I t) := by
  intro x y hxy
  have hx : IntervalIntegrable (deriv I) volume R x :=
    (hI.monotoneOn _).intervalIntegrable_deriv
  have hxyi : IntervalIntegrable (deriv I) volume x y :=
    (hI.monotoneOn _).intervalIntegrable_deriv
  have hadd := intervalIntegral.integral_add_adjacent_intervals hx hxyi
  have hn : 0 ≤ ∫ t in x..y, deriv I t :=
    intervalIntegral.integral_nonneg_of_forall hxy (fun _ => hI.deriv_nonneg)
  linarith

/-- The fixed-anchor primitive is absolutely continuous on each finite
interval from that anchor. Absolute continuity of the original area is not
assumed. -/
theorem bolsch_derivative_primitive_absolutelyContinuous {I : ℝ → ℝ}
    (hI : Monotone I) (R b : ℝ) :
    AbsolutelyContinuousOnInterval (fun r => ∫ t in R..r, deriv I t) R b := by
  have hi : IntervalIntegrable (deriv I) volume R b :=
    (hI.monotoneOn _).intervalIntegrable_deriv
  exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)

/-- The comparison with the actual monotone area in Bolsch's printed p550.
The primitive retains its original anchor when a later cutoff is chosen. -/
theorem bolsch_derivative_primitive_bounds {I : ℝ → ℝ} (hI : Monotone I)
    {R b : ℝ} (hRb : R ≤ b) :
    0 ≤ (∫ t in R..b, deriv I t) ∧
      (∫ t in R..b, deriv I t) ≤ I b - I R := by
  have hm : MonotoneOn I (uIcc R b) := hI.monotoneOn _
  have hmem := hm.intervalIntegral_deriv_mem_uIcc
  simpa only [uIcc_of_le (sub_nonneg.mpr (hI hRb)), mem_Icc] using hmem

/-- The a.e. derivative of the fixed-anchor primitive is the actual area
derivative, on each finite interval. No everywhere derivative substitution
is introduced. -/
theorem bolsch_derivative_primitive_ae_hasDerivAt {I : ℝ → ℝ} (hI : Monotone I)
    (R b : ℝ) :
    ∀ᵐ x : ℝ, x ∈ uIcc R b →
      HasDerivAt (fun r => ∫ t in R..r, deriv I t) (deriv I x) x := by
  have hi : IntervalIntegrable (deriv I) volume R b :=
    (hI.monotoneOn _).intervalIntegrable_deriv
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hxmem
  exact hx hxmem R (by simp)

end MCWDClassification
