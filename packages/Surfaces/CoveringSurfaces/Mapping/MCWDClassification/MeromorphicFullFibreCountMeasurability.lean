module
public import MCWDClassification.MeromorphicNoncriticalSphericalArea
public import MCWDClassification.MeromorphicCriticalValueNullExtension

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The FULL actual extended fibre count is BOREL measurable on the target
for an arbitrary measurable source subset of a regular open meromorphic
domain. The noncritical count is measurable; the two functions differ only
on the constructed countable critical-value set. Mathlib's countable-set
congruence theorem supplies exact measurability, not only an a.e. statement. -/
theorem measurable_full_fibre_encard_on_regular_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    Measurable (fun y => ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞)) := by
  have hd : DifferentiableOn ℂ f.representative U :=
    (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  obtain ⟨A,hAm,_,_,_,hAc⟩ :=
    MCWDClassification.exists_measurable_injective_partition_of_holomorphic_regular_set U.isOpen hd
  have hGm : MeasurableSet {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0} := by
    rw [←hAc]
    exact MeasurableSet.iUnion hAm
  let P : Set ℂ := {z ∈ S | deriv f.representative z ≠ 0}
  have hPm : MeasurableSet P := by
    have heq : P = S ∩ {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0} := by
      ext z
      constructor
      · exact fun h => ⟨h.1,hSU h.1,h.2⟩
      · exact fun h => ⟨h.1,h.2.2⟩
    rw [heq]
    exact hS.inter hGm
  have hm : Measurable (fun y => ({z ∈ P | f.representative z = y}.encard : ℝ≥0∞)) :=
    f.measurable_fibre_encard_of_noncritical_regular_source U hU hPm
      (fun _ hz => hSU hz.1) (fun _ hz => hz.2)
  apply hm.measurable_of_countable_ne
  apply (f.countable_criticalValues_on_regular_open hn U hU).mono
  intro y hne
  by_contra hy
  have heq := f.fibre_eq_noncritical_fibre_of_not_criticalValue U hSU y hy
  exact hne (congrArg (fun T : Set ℂ => (T.encard : ℝ≥0∞)) heq).symm

/-- Every FULL actual multiplicity superlevel set is Borel measurable,
including critical values and infinite fibres. This is the exact layer-set
interface for the subsequent Ahlfors mean-sheet estimates. -/
theorem measurableSet_full_fibre_encard_superlevel
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) (a : ℝ≥0∞) :
    MeasurableSet {y | a ≤ ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞)} := by
  exact measurableSet_le measurable_const (f.measurable_full_fibre_encard_on_regular_source hn U hU hS hSU)
end WanderingDynamics.PlaneMeromorphicMap