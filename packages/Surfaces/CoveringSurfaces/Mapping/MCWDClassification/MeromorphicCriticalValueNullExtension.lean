module
public import MCWDClassification.MeromorphicCountableCriticalValues
public import MCWDClassification.SphericalCriticalSourceDeletion
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The ACTUAL target critical-value exception set is Lebesgue null, from
its already proved countability, without properness. -/
theorem criticalValues_volume_zero_on_regular_open
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    volume (MCWDClassification.planeCriticalValues f.representative U) = 0 :=
  (f.countable_criticalValues_on_regular_open hn U hU).measure_zero volume

/-- At every noncritical target value, deleting critical source points
changes neither the actual fibre nor its cardinality. -/
theorem fibre_eq_noncritical_fibre_of_not_criticalValue
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    {S : Set ℂ} (hSU : S ⊆ U) (y : ℂ)
    (hy : y ∉ MCWDClassification.planeCriticalValues f.representative U) :
    {z ∈ S | f.representative z = y} =
      {z ∈ {w ∈ S | deriv f.representative w ≠ 0} | f.representative z = y} := by
  ext z
  constructor
  · rintro ⟨hz,hzy⟩
    refine ⟨⟨hz,?_⟩,hzy⟩
    intro hd
    exact hy ⟨z,⟨hSU hz,hd⟩,hzy⟩
  · exact fun h => ⟨h.1.1,h.2⟩

/-- Actual full and noncritical source-fibre counts agree almost everywhere
on the target. Infinite counts are retained as ENat.top, not truncated. -/
theorem ae_fibre_encard_eq_noncritical
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hSU : S ⊆ U) :
    ∀ᵐ y : ℂ ∂volume, ({z ∈ S | f.representative z = y}).encard =
      ({z ∈ {w ∈ S | deriv f.representative w ≠ 0} | f.representative z = y}).encard := by
  filter_upwards [(f.countable_criticalValues_on_regular_open hn U hU).ae_notMem volume] with y hy
  rw [f.fibre_eq_noncritical_fibre_of_not_criticalValue U hSU y hy]
  rfl

/-- The SAME spherical target-weighted counting integral is unchanged by
critical-source deletion. This is the target half of the full-area extension;
the full noninjective area identity remains a separate summation theorem. -/
theorem spherical_fibre_count_lintegral_eq_noncritical
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hSU : S ⊆ U) (g : ℂ → ℝ≥0∞) :
    (∫⁻ y : ℂ, ({z ∈ S | f.representative z = y}).encard.toENNReal *
      ENNReal.ofReal (4/(1+‖y‖^2)^2) * g y) =
    ∫⁻ y : ℂ, ({z ∈ {w ∈ S | deriv f.representative w ≠ 0} | f.representative z = y}).encard.toENNReal *
      ENNReal.ofReal (4/(1+‖y‖^2)^2) * g y := by
  apply lintegral_congr_ae
  filter_upwards [f.ae_fibre_encard_eq_noncritical hn U hU hSU] with y hy
  rw [hy]

end WanderingDynamics.PlaneMeromorphicMap
