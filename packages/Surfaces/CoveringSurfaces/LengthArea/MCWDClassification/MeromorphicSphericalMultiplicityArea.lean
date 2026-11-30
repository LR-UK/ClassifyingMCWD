module
public import MCWDClassification.MeromorphicNoncriticalSphericalArea
public import MCWDClassification.MeromorphicCriticalValueNullExtension

@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The noncritical portion of every ACTUAL measurable source subset is
measurable, using the constructed inverse-piece partition. -/
theorem measurableSet_noncritical_regular_source_subset
    (f : PlaneMeromorphicMap) (U : TopologicalSpace.Opens ℂ)
    (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    MeasurableSet {z ∈ S | deriv f.representative z ≠ 0} := by
  obtain ⟨A,hA,_,_,_,hcover⟩ :=
    MCWDClassification.exists_measurable_injective_partition_of_holomorphic_regular_set
      U.isOpen (f.analyticOnNhd_regularSet.mono hU).differentiableOn
  have hG : MeasurableSet {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0} := by
    rw [←hcover]
    exact MeasurableSet.iUnion hA
  have heq : {z ∈ S | deriv f.representative z ≠ 0} =
      S ∩ {z ∈ (U : Set ℂ) | deriv f.representative z ≠ 0} := by
    ext z
    constructor
    · exact fun h => ⟨h.1,hSU h.1,h.2⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  rw [heq]
  exact hS.inter hG

/-- The FULL actual fibre-count function is a.e. measurable. Exceptional
target critical values are proved countable/null, not assumed absent. -/
theorem aemeasurable_fibre_encard_on_regular_source
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    AEMeasurable (fun y : ℂ => ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞)) volume := by
  have hR := f.measurableSet_noncritical_regular_source_subset U hU hS hSU
  have hRU : {z ∈ S | deriv f.representative z ≠ 0} ⊆ (U : Set ℂ) := fun z hz => hSU hz.1
  have hm := f.measurable_fibre_encard_of_noncritical_regular_source U hU hR hRU (fun z hz => hz.2)
  have heq : (fun y : ℂ => ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞)) =ᵐ[volume]
      (fun y : ℂ => ({z ∈ {w ∈ S | deriv f.representative w ≠ 0} | f.representative z = y}.encard : ℝ≥0∞)) := by
    filter_upwards [f.ae_fibre_encard_eq_noncritical hn U hU hSU] with y hy
    exact congrArg ENat.toENNReal hy
  exact hm.aemeasurable.congr heq.symm

/-- The FULL noninjective weighted spherical area formula on the ACTUAL
regular meromorphic source, including critical source points and infinite
fibres. The Jacobian normalization is the same unit sphere as the Bolsch
cuts. Fibre counts and exceptional target nullity are derived, not inputs. -/
theorem spherical_lintegral_eq_fibre_count
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z)) =
      ∫⁻ y, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) * g y := by
  have hR := f.measurableSet_noncritical_regular_source_subset U hU hS hSU
  have hRU : {z ∈ S | deriv f.representative z ≠ 0} ⊆ (U : Set ℂ) := fun z hz => hSU hz.1
  calc
    _ = ∫⁻ z in {w ∈ S | deriv f.representative w ≠ 0},
        ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) * g (f.representative z) :=
      f.spherical_weighted_lintegral_eq_noncritical U hU hS hSU g
    _ = ∫⁻ y, ({z ∈ {w ∈ S | deriv f.representative w ≠ 0} | f.representative z = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) * g y :=
      f.spherical_lintegral_eq_fibre_count_of_noncritical U hU hR hRU (fun z hz => hz.2) g hg
    _ = _ := (f.spherical_fibre_count_lintegral_eq_noncritical hn U hU hSU g).symm

/-- The actual unweighted area-with-multiplicity identity. -/
theorem spherical_area_eq_integral_fibre_count
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
      ∫⁻ y, ({z ∈ S | f.representative z = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  simpa only [mul_one] using f.spherical_lintegral_eq_fibre_count hn U hU hS hSU
    (fun _ => 1) measurable_const

end WanderingDynamics.PlaneMeromorphicMap
