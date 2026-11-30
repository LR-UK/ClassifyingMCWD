module
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- The measure-theoretic Fatou step in logarithmic boundary uniqueness:
finite UNIFORM actual integrals prevent divergence to infinity on any
positive-measure set. No radial-nullity or analytic conclusion is assumed. -/
theorem ae_not_tendsto_top_of_uniform_lintegral_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ≥0∞) (hf : ∀ n,AEMeasurable (f n) μ)
    {C : ℝ≥0∞} (hC : C < ∞) (hbound : ∀ n,∫⁻ x,f n x ∂μ ≤ C) :
    ∀ᵐ x ∂μ,¬ Tendsto (fun n => f n x) atTop (𝓝 ∞) := by
  have hI : (∫⁻ x,liminf (fun n => f n x) atTop ∂μ) ≤ C :=
    (lintegral_liminf_le' hf).trans (liminf_le_of_frequently_le' (.of_forall hbound))
  have hfin : ∀ᵐ x ∂μ,liminf (fun n => f n x) atTop < ∞ :=
    ae_lt_top' (.liminf hf) (hI.trans_lt hC).ne
  filter_upwards [hfin] with x hx ht
  rw [ht.liminf_eq] at hx
  exact lt_irrefl _ hx

end MCWDClassification
