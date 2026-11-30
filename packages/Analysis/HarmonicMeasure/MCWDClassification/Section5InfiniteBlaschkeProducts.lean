module
public import MCWDClassification.Section5InfiniteBlaschkeFactors
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The classical infinite Blaschke product, indexed without choosing an enumeration.
The summability hypotheses in the results below guarantee its convergence on the disc. -/
def normalizedBlaschkeProduct {ι : Type*} (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∏' i, normalizedBlaschkeFactor (a i) z

/-- The Blaschke condition controls the error of the normalized factors at every
point of the disc. This is a direct application of the compact subdisc estimate. -/
theorem summable_normalizedBlaschkeFactor_sub_one {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun i => ‖normalizedBlaschkeFactor (a i) z - 1‖) := by
  exact (Summable.mul_left ((1 + ‖z‖) / (1 - ‖z‖)) hs).of_nonneg_of_le
    (fun _ => norm_nonneg _)
    (fun i => norm_normalizedBlaschkeFactor_sub_one_le (ha i) (norm_nonneg _) hz le_rfl)

/-- Under the Blaschke condition, finite normalized products converge locally
uniformly on the open unit disc. -/
theorem hasProdLocallyUniformlyOn_normalizedBlaschkeFactor {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖)) :
    HasProdLocallyUniformlyOn (fun i z => normalizedBlaschkeFactor (a i) z)
      (normalizedBlaschkeProduct a) (ball (0 : ℂ) 1) := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball
  intro K hKD hK
  obtain ⟨R, hR, hKR⟩ := exists_pos_lt_subset_ball (by norm_num : (0 : ℝ) < 1)
    hK.isClosed hKD
  have hbound : ∀ i, ∀ z ∈ K, ‖normalizedBlaschkeFactor (a i) z - 1‖ ≤
      ((1 + R) / (1 - R)) * (1 - ‖a i‖) := by
    intro i z hz
    apply norm_normalizedBlaschkeFactor_sub_one_le (ha i) hR.1.le hR.2
    exact (mem_ball_zero_iff.mp (hKR hz)).le
  have hcts : ∀ i, ContinuousOn (fun z => normalizedBlaschkeFactor (a i) z - 1) K := by
    intro i z hz
    apply ContinuousAt.continuousWithinAt
    exact ((analyticAt_normalizedBlaschkeFactor (ha i)
      (mem_ball_zero_iff.mp (hKD hz))).continuousAt).sub continuousAt_const
  have hp := Summable.hasProdUniformlyOn_one_add hK
    (Summable.mul_left ((1 + R) / (1 - R)) hs)
    (Filter.Eventually.of_forall hbound) hcts
  convert! hp using 1 <;> simp only [add_sub_cancel]
  rfl

/-- The convergent infinite Blaschke product is holomorphic on the disc. -/
theorem differentiableOn_normalizedBlaschkeProduct {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖)) :
    DifferentiableOn ℂ (normalizedBlaschkeProduct a) (ball (0 : ℂ) 1) := by
  apply (hasProdLocallyUniformlyOn_normalizedBlaschkeFactor ha hs).differentiableOn
    (Filter.Eventually.of_forall (fun s z hz => ?_)) isOpen_ball
  apply DifferentiableAt.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact analyticAt_normalizedBlaschkeFactor (ha i) (mem_ball_zero_iff.mp hz)

/-- The infinite product is bounded by one on the disc. -/
theorem norm_normalizedBlaschkeProduct_le_one {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) : ‖normalizedBlaschkeProduct a z‖ ≤ 1 := by
  have hp := (hasProdLocallyUniformlyOn_normalizedBlaschkeFactor ha hs).hasProd
    (mem_ball_zero_iff.mpr hz)
  apply le_of_tendsto hp.norm
  filter_upwards with s
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => (norm_normalizedBlaschkeFactor_lt_one (ha i) hz).le)

/-- Away from its prescribed zeros, the infinite Blaschke product does not vanish. -/
theorem normalizedBlaschkeProduct_ne_zero {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) (hza : ∀ i, z ≠ a i) : normalizedBlaschkeProduct a z ≠ 0 := by
  have hp := tprod_one_add_ne_zero_of_summable
    (f := fun i => normalizedBlaschkeFactor (a i) z - 1)
    (by simpa only [add_sub_cancel] using fun i => normalizedBlaschkeFactor_ne_zero (ha i) hz (hza i))
    (summable_normalizedBlaschkeFactor_sub_one ha hs hz)
  simpa only [add_sub_cancel, normalizedBlaschkeProduct] using hp

/-- The logarithms of the norms of the factors are absolutely summable. -/
theorem summable_log_norm_normalizedBlaschkeFactor {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun i => Real.log ‖normalizedBlaschkeFactor (a i) z‖) := by
  simpa only [add_sub_cancel] using
    (summable_normalizedBlaschkeFactor_sub_one ha hs hz).summable_log_norm_one_add

end MCWDClassification
