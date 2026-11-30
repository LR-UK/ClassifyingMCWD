module
public import MCWDClassification.InjectivePartitionFibreCardinality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
open Set Function MeasureTheory
open scoped ENNReal
noncomputable section
namespace MCWDClassification

/-- Actual fibre count is measurable when obtained from measurable image
pieces of a disjoint injective source partition. -/
theorem measurable_fibre_encard_of_injective_partition
    {X Y : Type*} [MeasurableSpace Y] (f : X → Y) (S : Set X) (A : ℕ → Set X)
    (hcover : (⋃ n, A n) = S) (hdis : Pairwise (Disjoint on A))
    (hinj : ∀ n, InjOn f (A n)) (himage : ∀ n, MeasurableSet (f '' A n)) :
    Measurable (fun w => ({z ∈ S | f z = w}.encard : ℝ≥0∞)) := by
  have heq : (fun w => ({z ∈ S | f z = w}.encard : ℝ≥0∞)) =
      (fun w => ∑' n, (f '' A n).indicator (fun _ => (1 : ℝ≥0∞)) w) := by
    funext w
    exact fibre_encard_eq_tsum_image_indicators f S A hcover hdis hinj w
  rw [heq]
  exact Measurable.tsum (fun n => measurable_const.indicator (himage n))

/-- Sum the ACTUAL one-sheet change-of-variables identities over a
measurable disjoint injective partition. The result counts the true source
fibres, by the constructed cardinality correspondence, not an assumed
multiplicity/indicator identity. -/
theorem lintegral_eq_fibre_encard_mul_of_injective_partition
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (S : Set X) (A : ℕ → Set X)
    (hcover : (⋃ n, A n) = S) (hdis : Pairwise (Disjoint on A))
    (hinj : ∀ n, InjOn f (A n)) (hA : ∀ n, MeasurableSet (A n))
    (himage : ∀ n, MeasurableSet (f '' A n))
    (φ : X → ℝ≥0∞) (ψ : Y → ℝ≥0∞) (hψ : Measurable ψ)
    (hlocal : ∀ n, (∫⁻ z in A n, φ z ∂μ) = ∫⁻ w in f '' A n, ψ w ∂ν) :
    (∫⁻ z in S, φ z ∂μ) =
      ∫⁻ w, ({z ∈ S | f z = w}.encard : ℝ≥0∞) * ψ w ∂ν := by
  calc
    (∫⁻ z in S, φ z ∂μ) = ∑' n, ∫⁻ z in A n, φ z ∂μ := by
      rw [←hcover]
      exact lintegral_iUnion hA hdis φ
    _ = ∑' n, ∫⁻ w in f '' A n, ψ w ∂ν := tsum_congr hlocal
    _ = ∑' n, ∫⁻ w, (f '' A n).indicator ψ w ∂ν := by
      apply tsum_congr
      intro n
      exact (lintegral_indicator (himage n) ψ).symm
    _ = ∫⁻ w, ∑' n, (f '' A n).indicator ψ w ∂ν :=
      (lintegral_tsum (fun n => (hψ.indicator (himage n)).aemeasurable)).symm
    _ = ∫⁻ w, ({z ∈ S | f z = w}.encard : ℝ≥0∞) * ψ w ∂ν := by
      apply lintegral_congr
      intro w
      exact tsum_image_indicators_eq_fibre_encard_mul f S A hcover hdis hinj ψ w
end MCWDClassification