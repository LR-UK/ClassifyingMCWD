module
public import MCWDClassification.FiniteMultiplicityLayerCake
public import MCWDClassification.MeromorphicAnalyticRadialCountedArea

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Compact actual regular source data chooses ONE finite analytic-count
bound. Every measurable source subset then has a canonical finite sum of
spherical superlevel areas, with all layer sets Borel. This is measurable
counted-area algebra, not geometric branched-sheet/boundary information. -/
theorem compact_regular_analytic_multiplicity_finite_layer_cake
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ f.regularSet) :
    ∃ N : ℕ,
      (∀ S : Set ℂ, S ⊆ K → ∀ y, MCWDClassification.fibreMultiplicity f.representative S y ≤ (N : ℕ∞)) ∧
      ∀ S : Set ℂ, MeasurableSet S → S ⊆ K →
        (∀ j : ℕ, MeasurableSet {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative S y}) ∧
        (∫⁻ z in S, ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) =
          ∑ j ∈ Finset.range N, ∫⁻ y in {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative S y},
            ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  obtain ⟨N,hN⟩ := f.exists_uniform_weighted_valence_compact_regular hn hK hKr
  let U : TopologicalSpace.Opens ℂ := ⟨f.regularSet,f.isOpen_regularSet⟩
  have hwr : Measurable (fun y : ℂ => (4 : ℝ)/(1+‖y‖^2)^2) :=
    measurable_const.div ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const 2)
  have hw : Measurable (fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)) :=
    ENNReal.continuous_ofReal.measurable.comp hwr
  refine ⟨N,hN,?_⟩
  intro S hS hSK
  have hSU : S ⊆ U := hSK.trans hKr
  have hm := f.measurable_analytic_fibreMultiplicity_on_regular_source hn U Subset.rfl hS hSU
  have hlevels (j : ℕ) : MeasurableSet
      {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative S y} := by
    have heq : {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative S y} =
        {y | ((j+1 : ℕ∞) : ℝ≥0∞) ≤ (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞)} := by
      ext y
      exact ENat.toENNReal_le.symm
    rw [heq]
    exact measurableSet_le measurable_const hm
  refine ⟨hlevels,?_⟩
  rw [f.spherical_area_eq_integral_analytic_fibreMultiplicity hn U Subset.rfl hS hSU]
  exact MCWDClassification.lintegral_bounded_enat_mul_eq_sum_superlevels volume
    (MCWDClassification.fibreMultiplicity f.representative S) hm N (hN S hSK)
    (fun y => ENNReal.ofReal (4/(1+‖y‖^2)^2)) hw

/-- The SAME real Bolsch area of an actual compact radial cut is the finite
sum of σ-areas of its canonical ANALYTIC multiplicity superlevels inΩ.
The finite bound is derived from the actual compact regular closure, not
supplied. No geometric layer/Jordan/boundary-length decomposition is claimed. -/
theorem forwardComponent_radial_cut_finite_analytic_layer_cake
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    ∃ N : ℕ,
      (∀ S : Set ℂ, S ⊆ closure C → ∀ y, MCWDClassification.fibreMultiplicity f.representative S y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ, MeasurableSet {y ∈ Ω | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y}) ∧
      ENNReal.ofReal (∫ w in C, (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w)^2) =
        ∑ j ∈ Finset.range N, ∫⁻ y in {y ∈ Ω | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y},
          ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  obtain ⟨N,hN⟩ := f.forwardComponent_radial_cut_uniform_analytic_valence hn hz n hΩk hΩV a R
  obtain ⟨_,hCr,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hCopen : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  let U : TopologicalSpace.Opens ℂ := ⟨f.regularSet,f.isOpen_regularSet⟩
  have hCU : C ⊆ U := subset_closure.trans hCr
  have hm := f.measurable_analytic_fibreMultiplicity_on_regular_source hn U Subset.rfl hCopen.measurableSet hCU
  have hlevels (j : ℕ) : MeasurableSet
      {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y} := by
    have heq : {y | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y} =
        {y | ((j+1 : ℕ∞) : ℝ≥0∞) ≤ (MCWDClassification.fibreMultiplicity f.representative C y : ℝ≥0∞)} := by
      ext y
      exact ENat.toENNReal_le.symm
    rw [heq]
    exact measurableSet_le measurable_const hm
  have hwr : Measurable (fun y : ℂ => (4 : ℝ)/(1+‖y‖^2)^2) :=
    measurable_const.div ((measurable_const.add (measurable_id.norm.pow_const 2)).pow_const 2)
  have hw : Measurable (fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)) :=
    ENNReal.continuous_ofReal.measurable.comp hwr
  have hcake := MCWDClassification.lintegral_bounded_enat_mul_eq_sum_superlevels (volume.restrict Ω)
    (MCWDClassification.fibreMultiplicity f.representative C) hm N (hN C subset_closure)
    (fun y => ENNReal.ofReal (4/(1+‖y‖^2)^2)) hw
  refine ⟨N,hN,fun j => hΩ.measurableSet.inter (hlevels j),?_⟩
  calc
    _ = ∫⁻ y in Ω, (MCWDClassification.fibreMultiplicity f.representative C y : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2) :=
      (f.forwardComponent_radial_cut_area_eq_analytic_counted_integral hn hz n hΩ hΩk hΩV a R).symm
    _ = _ := hcake
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.restrict_restrict (hlevels j),inter_comm]
      rfl
end WanderingDynamics.PlaneMeromorphicMap