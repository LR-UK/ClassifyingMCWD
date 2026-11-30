module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Topology.EMetricSpace.BoundedVariation
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MCWDClassification
/-- Finite-partition variation is bounded by an integrable nonnegative speed
majorant. Each partition segment uses Mathlib's displacement/FTC estimate. -/
theorem eVariationOn_le_ofReal_intervalIntegral_of_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (B : ℝ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hfB : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ B t)
    (hBi : IntervalIntegrable B volume a b) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, B t) := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  have hint {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      IntervalIntegrable B volume x y :=
    hBi.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le hab]; exact Icc_subset_Icc hax hyb)
  have hstep (i : ℕ) : edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal (∫ t in u i..u (i + 1), B t) := by
    have hxy := hu (Nat.le_succ i)
    have hsub : Icc (u i) (u (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (us i).1 (us (i + 1)).2
    have hsubo : Ioo (u i) (u (i + 1)) ⊆ Ioo a b :=
      Ioo_subset_Ioo (us i).1 (us (i + 1)).2
    have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hxy
      (hfc.mono hsub) (hfd.mono hsubo)
      (Filter.Eventually.of_forall (fun t ht => hfB t (hsubo ht)))
      (hint (us i).1 hxy (us (i + 1)).2)
    simpa only [edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hh
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in u i..u (i + 1), B t) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ∫ t in u i..u (i + 1), B t) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        intervalIntegral.integral_nonneg_of_forall (hu (Nat.le_succ i)) hB)).symm
    _ = ENNReal.ofReal (∫ t in u 0..u n, B t) := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
        hint (us i).1 (hu (Nat.le_succ i)) (us (i + 1)).2)]
    _ ≤ ENNReal.ofReal (∫ t in a..b, B t) :=
      ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_interval
        (us 0).1 (hu (Nat.zero_le n)) (us n).2
        (Filter.Eventually.of_forall hB) hBi)

/-- The same upper bound as a genuine nonnegative speed integral. Endpoints
are null for real volume, so the open interval retains the full bound. -/
theorem eVariationOn_le_lintegral_of_deriv_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (B : ℝ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hfB : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ B t)
    (hBi : IntervalIntegrable B volume a b) :
    eVariationOn f (Icc a b) ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (B t) := by
  have hcast : ENNReal.ofReal (∫ t in a..b, B t) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (B t) := by
    rw [intervalIntegral.integral_of_le hab]
    have hi : IntegrableOn B (Ioc a b) volume := by
      simpa only [uIoc_of_le hab] using hBi.1
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hB)]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
  rw [← hcast]
  exact eVariationOn_le_ofReal_intervalIntegral_of_deriv_bound hab hfc hfd B hB hfB hBi
end MCWDClassification
