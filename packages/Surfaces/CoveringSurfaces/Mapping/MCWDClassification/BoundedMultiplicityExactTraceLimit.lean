module
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Exact trace convergence from DERIVED eventual inverse-branch counts.
The original measure and varying spherical speed are retained; no integral
or normalized mean convergence is assumed. -/
theorem bounded_multiplicity_trace_tendsto_of_eventual_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (hμ : μ univ ≠ ∞)
    (m σ : ℕ → X → ℝ≥0∞) (b σ₀ : X → ℝ≥0∞)
    (hm : ∀ n,Measurable (m n)) (hσ : ∀ n,Measurable (σ n))
    (N : ℕ) (hN : ∀ n x,m n x ≤ (N : ℝ≥0∞))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞) (hC : ∀ n x,σ n x ≤ C)
    (heq : ∀ᵐ x ∂μ,∀ᶠ n in atTop,m n x = b x)
    (hσlim : ∀ᵐ x ∂μ,Tendsto (fun n => σ n x) atTop (𝓝 (σ₀ x))) :
    Tendsto (fun n => ∫⁻ x,m n x*σ n x ∂μ) atTop (𝓝 (∫⁻ x,b x*σ₀ x ∂μ)) := by
  have hdom (n : ℕ) : (fun x => m n x*σ n x) ≤ᵐ[μ] (fun _ => (N : ℝ≥0∞)*C) :=
    ae_of_all μ (fun x => mul_le_mul' (hN n x) (hC n x))
  have hfin : (∫⁻ _x,(N : ℝ≥0∞)*C ∂μ) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hCfin) hμ
  have hlim : ∀ᵐ x ∂μ,Tendsto (fun n => m n x*σ n x) atTop (𝓝 (b x*σ₀ x)) := by
    filter_upwards [heq,hσlim] with x hxeq hxlim
    obtain ⟨n,hn⟩ := hxeq.exists
    have hbfin : b x ≠ ∞ := ne_top_of_le_ne_top (by simp : (N : ℝ≥0∞) ≠ ∞) (hn ▸ hN n x)
    apply (ENNReal.Tendsto.const_mul hxlim (Or.inr hbfin)).congr'
    filter_upwards [hxeq] with n hn
    rw [hn]
  exact tendsto_lintegral_of_dominated_convergence (fun _ => (N : ℝ≥0∞)*C)
    (fun n => (hm n).mul (hσ n)) hdom hfin hlim

/-- Normalize the exact ORIGINAL trace limit by its true varying full test
trace. Positivity/finiteness refer only to the ordinary limit denominator;
no boundary-count/coverage or trace conclusion is an input. -/
theorem bounded_multiplicity_normalized_trace_tendsto_of_eventual_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (hμ : μ univ ≠ ∞)
    (m σ : ℕ → X → ℝ≥0∞) (b σ₀ : X → ℝ≥0∞)
    (hm : ∀ n,Measurable (m n)) (hσ : ∀ n,Measurable (σ n))
    (N : ℕ) (hN : ∀ n x,m n x ≤ (N : ℝ≥0∞))
    (C : ℝ≥0∞) (hCfin : C ≠ ∞) (hC : ∀ n x,σ n x ≤ C)
    (heq : ∀ᵐ x ∂μ,∀ᶠ n in atTop,m n x = b x)
    (hσlim : ∀ᵐ x ∂μ,Tendsto (fun n => σ n x) atTop (𝓝 (σ₀ x)))
    (hpos : 0 < ∫⁻ x,σ₀ x ∂μ) (hfinite : (∫⁻ x,σ₀ x ∂μ) ≠ ∞) :
    Tendsto (fun n => (∫⁻ x,m n x*σ n x ∂μ)/(∫⁻ x,σ n x ∂μ)) atTop
      (𝓝 ((∫⁻ x,b x*σ₀ x ∂μ)/(∫⁻ x,σ₀ x ∂μ))) := by
  have hnum := bounded_multiplicity_trace_tendsto_of_eventual_eq μ hμ m σ b σ₀ hm hσ N hN C hCfin hC heq hσlim
  have hden := bounded_multiplicity_trace_tendsto_of_eventual_eq μ hμ (fun _ _ => 1) σ
    (fun _ => 1) σ₀ (fun _ => measurable_const) hσ 1 (by intros;norm_num) C hCfin hC
    (ae_of_all μ (fun _ => Eventually.of_forall (fun _ => rfl))) hσlim
  simp only [one_mul] at hden
  exact ENNReal.Tendsto.div hnum (Or.inr hpos.ne') hden (Or.inl hfinite)
end MCWDClassification
