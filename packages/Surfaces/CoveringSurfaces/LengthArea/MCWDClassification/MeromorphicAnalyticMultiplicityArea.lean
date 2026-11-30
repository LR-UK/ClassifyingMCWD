module
public import MCWDClassification.NoncriticalInfiniteFibreMultiplicity
public import MCWDClassification.MeromorphicFullFibreCountMeasurability
public import MCWDClassification.MeromorphicSphericalMultiplicityArea

@[expose] public section
noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- At EVERY noncritical target value the existing analytic multiplicity
count, including infinite fibres, agrees with actual distinct fibre count. -/
theorem analytic_fibreMultiplicity_eq_encard_off_criticalValues
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hSU : S ⊆ U) (y : ℂ)
    (hy : y ∉ MCWDClassification.planeCriticalValues f.representative U) :
    MCWDClassification.fibreMultiplicity f.representative S y =
      {z ∈ S | f.representative z = y}.encard := by
  apply MCWDClassification.fibreMultiplicity_eq_encard_of_noncritical_fibre
    (f.analyticOnNhd_regularSet.mono (hSU.trans hU))
  intro z hz hd
  exact hy ⟨z,⟨hSU hz.1,hd⟩,hz.2⟩

/-- Analytic and distinct fibre counts agree a.e. on the actual target;
all exceptional critical values are derived to be countable/null. -/
theorem ae_analytic_fibreMultiplicity_eq_encard
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hSU : S ⊆ U) :
    ∀ᵐ y : ℂ ∂volume, MCWDClassification.fibreMultiplicity f.representative S y =
      {z ∈ S | f.representative z = y}.encard := by
  filter_upwards [(f.countable_criticalValues_on_regular_open hn U hU).ae_notMem volume] with y hy
  exact f.analytic_fibreMultiplicity_eq_encard_off_criticalValues U hU hSU y hy

/-- The existing ANALYTIC fibreMultiplicity count is exactly Borel
measurable, with critical local orders retained. This is countable-set
congruence with the full distinct count, not a measure-completion argument. -/
theorem measurable_analytic_fibreMultiplicity_on_regular_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    Measurable (fun y => (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞)) := by
  apply (f.measurable_full_fibre_encard_on_regular_source hn U hU hS hSU).measurable_of_countable_ne
  apply (f.countable_criticalValues_on_regular_open hn U hU).mono
  intro y hne
  by_contra hy
  have heq := f.analytic_fibreMultiplicity_eq_encard_off_criticalValues U hU hSU y hy
  exact hne (congrArg ENat.toENNReal heq).symm

/-- Actual analytic multiplicity superlevel sets are Borel, including
critical values and infinite counts. This does not construct the geometric
branched-sheet layers used in the relative Ahlfors theorem. -/
theorem measurableSet_analytic_fibreMultiplicity_superlevel
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) (a : ℝ≥0∞) :
    MeasurableSet {y | a ≤ (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞)} :=
  measurableSet_le measurable_const (f.measurable_analytic_fibreMultiplicity_on_regular_source hn U hU hS hSU)

/-- The actual weighted spherical area formula with ANALYTIC
fibreMultiplicity, retaining ramification at critical points and infinite
fibres. It follows from the full distinct-count formula and the proved
a.e. equality; no multiplicity identity is assumed. -/
theorem spherical_lintegral_eq_analytic_fibreMultiplicity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)) =
      ∫⁻ y, (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) * g y := by
  rw [f.spherical_lintegral_eq_fibre_count hn U hU hS hSU g hg]
  apply lintegral_congr_ae
  filter_upwards [f.ae_analytic_fibreMultiplicity_eq_encard hn U hU hSU] with y hy
  rw [hy]

/-- The actual unweighted spherical area-with-ANALYTIC-multiplicity
identity, in the same unit-sphere normalization as the Bolsch cuts. -/
theorem spherical_area_eq_integral_analytic_fibreMultiplicity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
      ∫⁻ y, (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  simpa only [mul_one] using f.spherical_lintegral_eq_analytic_fibreMultiplicity hn U hU hS hSU
    (fun _ => 1) measurable_const
end WanderingDynamics.PlaneMeromorphicMap