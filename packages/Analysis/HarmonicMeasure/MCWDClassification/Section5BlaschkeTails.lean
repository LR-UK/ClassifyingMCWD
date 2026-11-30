module
public import MCWDClassification.Section5BlaschkeGreenSeries
public import MCWDClassification.Section5ComplexFatouBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The phase normalization makes the origin value positive real. -/
theorem normalizedBlaschkeFactor_zero_of_ne {a : ℂ} (ha : a ≠ 0) :
    normalizedBlaschkeFactor a 0 = (‖a‖ : ℂ) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
  have hsq : conj a * a = (‖a‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj']
  simp only [normalizedBlaschkeFactor, ite_eq_right ha, FunctionTheory.blaschkeFactor,
    sub_zero, mul_zero, zero_sub, div_one]
  field_simp
  linear_combination hsq

/-- Each normalized factor extends continuously to the boundary circle. -/
theorem continuousAt_normalizedBlaschkeFactor {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ContinuousAt (normalizedBlaschkeFactor a) z := by
  by_cases ha0 : a = 0
  · have heq : normalizedBlaschkeFactor a = id := by
      funext w
      simp [normalizedBlaschkeFactor, ha0]
    rw [heq]
    exact continuousAt_id
  · have heq : normalizedBlaschkeFactor a =
        (fun w => -(conj a / (‖a‖ : ℂ)) * FunctionTheory.blaschkeFactor a w) := by
      funext w
      exact ite_eq_right ha0
    rw [heq]
    apply ContinuousAt.mul continuousAt_const
    unfold FunctionTheory.blaschkeFactor
    exact (continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      (FunctionTheory.blaschke_denominator_ne_zero ha hz)

theorem norm_normalizedBlaschkeFactor_boundary {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) : ‖normalizedBlaschkeFactor a z‖ = 1 := by
  rw [norm_normalizedBlaschkeFactor_eq]
  exact FunctionTheory.norm_blaschkeFactor_eq_one ha hz

/-- Removing finitely many factors preserves the Blaschke condition. -/
theorem summable_blaschke_complement {ι : Type*} {a : ι → ℂ}
    (hs : Summable (fun i => 1 - ‖a i‖)) (s : Finset ι) :
    Summable (fun i : {i // i ∉ s} => 1 - ‖a i‖) :=
  hs.comp_injective Subtype.coe_injective

/-- The finite head times the convergent tail is the full product. -/
theorem normalizedBlaschkeProduct_head_mul_tail {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    (s : Finset ι) {z : ℂ} (hz : ‖z‖ < 1) :
    (∏ i ∈ s, normalizedBlaschkeFactor (a i) z) *
      normalizedBlaschkeProduct (fun i : {i // i ∉ s} => a i) z =
      normalizedBlaschkeProduct a z := by
  classical
  have hhead := (hasProd_fintype
    (fun i : (↑s : Set ι) => normalizedBlaschkeFactor (a i) z)).multipliable
  have htail := ((hasProdLocallyUniformlyOn_normalizedBlaschkeFactor
    (fun i : {i // i ∉ s} => ha i) (summable_blaschke_complement hs s)).hasProd
    (mem_ball_zero_iff.mpr hz)).multipliable
  have heq := Multipliable.tprod_mul_tprod_compl
    (f := fun i => normalizedBlaschkeFactor (a i) z) (s := (↑s : Set ι)) hhead htail
  change (∏ i ∈ s, normalizedBlaschkeFactor (a i) z) *
    (∏' i : ↑((↑s : Set ι)ᶜ), normalizedBlaschkeFactor (a i) z) =
      ∏' i, normalizedBlaschkeFactor (a i) z
  rw [← Finset.tprod_subtype' s (fun i => normalizedBlaschkeFactor (a i) z)]
  exact heq

/-- The tails tend to one at the origin, provided the origin is not a zero. -/
theorem tendsto_normalizedBlaschkeProduct_tail_zero {ι : Type*} {a : ι → ℂ}
    (ha : ∀ i, ‖a i‖ < 1) (hs : Summable (fun i => 1 - ‖a i‖))
    (ha0 : ∀ i, a i ≠ 0) :
    Tendsto (fun s : Finset ι =>
      normalizedBlaschkeProduct (fun i : {i // i ∉ s} => a i) 0) atTop (𝓝 1) := by
  have hp := (hasProdLocallyUniformlyOn_normalizedBlaschkeFactor ha hs).hasProd
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hB := normalizedBlaschkeProduct_ne_zero ha hs (z := 0) (by norm_num)
    (fun i => (ha0 i).symm)
  have hq := (tendsto_const_nhds (x := normalizedBlaschkeProduct a 0)).div hp hB
  have heq (s : Finset ι) :
      normalizedBlaschkeProduct (fun i : {i // i ∉ s} => a i) 0 =
        normalizedBlaschkeProduct a 0 / (∏ i ∈ s, normalizedBlaschkeFactor (a i) 0) := by
    have hhead : (∏ i ∈ s, normalizedBlaschkeFactor (a i) 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi =>
        normalizedBlaschkeFactor_ne_zero (ha i) (by norm_num) (ha0 i).symm)
    apply (eq_div_iff hhead).mpr
    simpa only [mul_comm] using normalizedBlaschkeProduct_head_mul_tail ha hs s
      (z := 0) (by norm_num)
  have hq' : Tendsto (fun s : Finset ι => normalizedBlaschkeProduct a 0 /
      (∏ i ∈ s, normalizedBlaschkeFactor (a i) 0)) atTop (𝓝 1) := by
    convert! hq using 1; simp only [div_self hB]
  exact hq'.congr (fun s => (heq s).symm)

end MCWDClassification
