module
public import MCWDClassification.HolomorphicLocalPower
public import MCWDClassification.ProngedModels
public import Mathlib.Analysis.Calculus.Deriv.Pow
/-! # Regular coordinates away from pronged singularities

Source: source/MCWD.pdf, the local pronged models and the author's
separation argument for uniqueness. Analytic root existence is reused
from the existing Tau Ceti theorem through HolomorphicLocalPower.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.ProngedModels

/-- Away from zero, the power map has an analytic square-root coordinate
with the prescribed root value and nonzero derivative. The analytic-root
existence is reused from Tau Ceti. -/
theorem exists_local_square_root_of_power
    {m : ℕ} (hm : 0 < m) {z a : ℂ} (hz : z ≠ 0) (ha : a ^ 2 = z ^ m) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ q z = a ∧ deriv q z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, (q w) ^ 2 = w ^ m := by
  have hf : AnalyticAt ℂ (fun w : ℂ => w ^ m) z := analyticAt_id.pow m
  obtain ⟨q, hq, hroot⟩ :=
    (TauCeti.exists_eventuallyEq_pow_iff_dvd hf (show (2 : ℕ) ≠ 0 by decide)).mpr (by
      rw [hf.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hz)]
      exact dvd_zero 2)
  have hroot' : (fun w : ℂ => w ^ m) =ᶠ[𝓝 z] (fun w => q w ^ 2) := hroot
  have hdF : (m : ℂ) * z ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) (pow_ne_zero _ hz)
  have hdq : deriv q z ≠ 0 := by
    intro hd
    have heq := hroot'.deriv_eq
    have hder : HasDerivAt (fun w : ℂ => q w ^ 2)
        (2 * q z ^ (2 - 1) * deriv q z) z :=
      hq.differentiableAt.hasDerivAt.pow 2
    rw [(hasDerivAt_pow m z).deriv, hder.deriv] at heq
    simp only [hd, mul_zero] at heq
    exact hdF heq
  have hvalue : (q z) ^ 2 = a ^ 2 :=
    (Filter.EventuallyEq.eq_of_nhds hroot').symm.trans ha.symm
  rcases eq_or_eq_neg_of_sq_eq_sq hvalue with hqa | hqa
  · exact ⟨q, hq, hqa, hdq, hroot'.symm⟩
  · refine ⟨fun w => -q w, hq.neg, ?_, ?_, ?_⟩
    · simp only [hqa, neg_neg]
    · change deriv (-q) z ≠ 0
      rw [hq.differentiableAt.hasDerivAt.neg.deriv]
      exact neg_ne_zero.mpr hdq
    · filter_upwards [hroot] with w hw
      simpa only [neg_sq] using hw.symm

end MCWDClassification.ProngedModels
