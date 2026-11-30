module
public import MCWDClassification.FiniteMultiplicityLayerCake
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Counting ORIGINAL covered edge images with their original weight,
without replacing the parameter integral by an image measure. -/
theorem finite_coverage_card_mul_eq_sum_indicators
    {β X : Type*} (I : Finset β) (V : β → Set X) (σ : X → ℝ≥0∞) (x : X) :
    (((I.filter (fun b => x ∈ V b)).card : ℕ) : ℝ≥0∞)*σ x =
      ∑ b ∈ I,(V b).indicator σ x := by
  classical
  rw [←Finset.sum_boole,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : x ∈ V b <;> simp [h]

/-- Integrate an a.e. exact finite ORIGINAL-image coverage count. The
pointwise coverage identity is the explicit combinatorial input; the
weighted sum identity is derived by the existing finite integral theorem. -/
theorem lintegral_ae_finite_coverage_eq_sum
    {β X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Finset β) (V : β → Set X) (hV : ∀ b ∈ I,MeasurableSet (V b))
    (m : X → ℕ∞)
    (hcount : ∀ᵐ x ∂μ,m x = ((I.filter (fun b => x ∈ V b)).card : ℕ∞))
    (σ : X → ℝ≥0∞) (hσ : Measurable σ) :
    (∫⁻ x,(m x : ℝ≥0∞)*σ x ∂μ) = ∑ b ∈ I,∫⁻ x in V b,σ x ∂μ := by
  classical
  calc
    _ = ∫⁻ x,∑ b ∈ I,(V b).indicator σ x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hcount] with x hx
      rw [hx]
      simpa using finite_coverage_card_mul_eq_sum_indicators I V σ x
    _ = ∑ b ∈ I,∫⁻ x,(V b).indicator σ x ∂μ :=
      lintegral_finsetSum I (fun b hb => hσ.indicator (hV b hb))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      exact lintegral_indicator (hV b hb) σ

/-- Actual normalized image-coverage weights sum to the normalized
boundary count, and each lies between zero and one. Finiteness of each
piece integral follows from the ORIGINAL whole test integral. -/
theorem normalized_finite_coverage_sum_and_bounds
    {β X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Finset β) (V : β → Set X) (hV : ∀ b ∈ I,MeasurableSet (V b))
    (m : X → ℕ∞)
    (hcount : ∀ᵐ x ∂μ,m x = ((I.filter (fun b => x ∈ V b)).card : ℕ∞))
    (σ : X → ℝ≥0∞) (hσ : Measurable σ)
    (hpos : (∫⁻ x,σ x ∂μ) ≠ 0) (hfin : (∫⁻ x,σ x ∂μ) ≠ ∞) :
    (∫⁻ x,(m x : ℝ≥0∞)*σ x ∂μ)/(∫⁻ x,σ x ∂μ) =
      ∑ b ∈ I,(∫⁻ x in V b,σ x ∂μ)/(∫⁻ x,σ x ∂μ) ∧
      ∀ b ∈ I,(∫⁻ x in V b,σ x ∂μ) ≠ ∞ ∧
        (∫⁻ x in V b,σ x ∂μ)/(∫⁻ x,σ x ∂μ) ≤ 1 := by
  rw [lintegral_ae_finite_coverage_eq_sum μ I V hV m hcount σ hσ]
  refine ⟨ENNReal.sum_div _,?_⟩
  intro b _
  have hle : (∫⁻ x in V b,σ x ∂μ) ≤ ∫⁻ x,σ x ∂μ := by
      calc
        _ ≤ ∫⁻ x in univ,σ x ∂μ := lintegral_mono_set (subset_univ _)
        _ = _ := by simp
  exact ⟨ne_top_of_le_ne_top hfin hle,(ENNReal.div_le_iff hpos hfin).mpr (by simpa using hle)⟩

/-- The SAME normalization in real arithmetic, with total boundary
integral finiteness DERIVED from the finite original coverage sum. -/
theorem finite_coverage_real_normalized_sum
    {β X : Type*} [MeasurableSpace X] (μ : Measure X)
    (I : Finset β) (V : β → Set X) (hV : ∀ b ∈ I,MeasurableSet (V b))
    (m : X → ℕ∞)
    (hcount : ∀ᵐ x ∂μ,m x = ((I.filter (fun b => x ∈ V b)).card : ℕ∞))
    (σ : X → ℝ≥0∞) (hσ : Measurable σ) (hfin : (∫⁻ x,σ x ∂μ) ≠ ∞) :
    (∫⁻ x,(m x : ℝ≥0∞)*σ x ∂μ) ≠ ∞ ∧
      (∫⁻ x,(m x : ℝ≥0∞)*σ x ∂μ).toReal/(∫⁻ x,σ x ∂μ).toReal =
        ∑ b ∈ I,(∫⁻ x in V b,σ x ∂μ).toReal/(∫⁻ x,σ x ∂μ).toReal := by
  have heq := lintegral_ae_finite_coverage_eq_sum μ I V hV m hcount σ hσ
  have hb (b : β) (_hb : b ∈ I) : (∫⁻ x in V b,σ x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (by
      calc
        _ ≤ ∫⁻ x in univ,σ x ∂μ := lintegral_mono_set (subset_univ _)
        _ = _ := by simp)
  rw [heq]
  refine ⟨ENNReal.sum_ne_top.mpr hb,?_⟩
  rw [ENNReal.toReal_sum hb,Finset.sum_div]
end MCWDClassification
