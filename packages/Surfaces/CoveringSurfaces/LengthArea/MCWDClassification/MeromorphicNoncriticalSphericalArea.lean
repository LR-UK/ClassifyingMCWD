module
public import MCWDClassification.HolomorphicNoncriticalSubsetPartition
public import MCWDClassification.InjectivePartitionAreaAssembly
public import MCWDClassification.MeromorphicInjectiveSphericalArea

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Full NONINJECTIVE spherical area accounting on any measurable
NONCRITICAL subset of the ACTUAL regular meromorphic source. The true
extended fibre count is measurable, and every measurable target weight
satisfies the weighted area formula. The countable inverse partition,
image measurability and cardinality correspondence are constructed. -/
theorem measurable_fibre_count_and_spherical_area_formula_of_noncritical
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hreg : ∀ z ∈ S, deriv f.representative z ≠ 0) :
    Measurable (fun w => ({z ∈ S | f.representative z = w}.encard : ℝ≥0∞)) ∧
      ∀ g : ℂ → ℝ≥0∞, Measurable g →
        (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)) =
        ∫⁻ w, ({z ∈ S | f.representative z = w}.encard : ℝ≥0∞) *
          ENNReal.ofReal (4/(1+‖w‖^2)^2) * g w := by
  have hd : DifferentiableOn ℂ f.representative U :=
    (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  obtain ⟨A,hAm,hAs,hAi,hAd,hAc,hAim⟩ :=
    MCWDClassification.exists_injective_measurable_partition_of_noncritical_subset U.isOpen hd hS hSU hreg
  refine ⟨MCWDClassification.measurable_fibre_encard_of_injective_partition
    f.representative S A hAc hAd hAi hAim,?_⟩
  intro g hg
  have hwr : Measurable (fun w : ℂ => (4 : ℝ)/(1+‖w‖^2)^2) :=
    measurable_const.div ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const 2)
  have hw : Measurable (fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)) :=
    ENNReal.continuous_ofReal.measurable.comp hwr
  have heq := MCWDClassification.lintegral_eq_fibre_encard_mul_of_injective_partition
    volume volume f.representative S A hAc hAd hAi hAm hAim
    (fun z => ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z))
    (fun w => ENNReal.ofReal (4/(1+‖w‖^2)^2) * g w) (hw.mul hg)
    (fun n => (f.spherical_lintegral_image_eq_of_injOn_regular U hU
      (hAm n) ((hAs n).trans hSU) (hAi n) g).symm)
  simpa only [mul_assoc] using heq

/-- The actual extended fibre count on a measurable noncritical source
subset is a measurable target function. -/
theorem measurable_fibre_encard_of_noncritical_regular_source
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hreg : ∀ z ∈ S, deriv f.representative z ≠ 0) :
    Measurable (fun w => ({z ∈ S | f.representative z = w}.encard : ℝ≥0∞)) :=
  (f.measurable_fibre_count_and_spherical_area_formula_of_noncritical U hU hS hSU hreg).1

/-- The exact arbitrary-measurable-weight NONINJECTIVE spherical area
formula on the actual noncritical source. Critical-point extension is a
separate theorem, not an implicit hypothesis or a multiplicity premise. -/
theorem spherical_lintegral_eq_fibre_count_of_noncritical
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hreg : ∀ z ∈ S, deriv f.representative z ≠ 0)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)) =
      ∫⁻ w, ({z ∈ S | f.representative z = w}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖w‖^2)^2) * g w :=
  (f.measurable_fibre_count_and_spherical_area_formula_of_noncritical U hU hS hSU hreg).2 g hg
end WanderingDynamics.PlaneMeromorphicMap