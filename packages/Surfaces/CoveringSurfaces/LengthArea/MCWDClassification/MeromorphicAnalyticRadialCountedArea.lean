module
public import MCWDClassification.MeromorphicAnalyticMultiplicityArea
public import MCWDClassification.MeromorphicRadialCountedArea
public import MCWDClassification.MeromorphicCompactUniformValence

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Target area with ANALYTIC multiplicities equals ordinary counted area.
The exceptional values are null, while all local critical orders remain
in the analytic count itself. No geometric layer identification is assumed. -/
theorem counted_target_area_eq_analytic_fibreMultiplicity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {S : Set ℂ} (hSU : S ⊆ U) (Ω : Set ℂ) :
    (∫⁻ y in Ω, (MCWDClassification.fibreMultiplicity f.representative S y : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) =
    ∫⁻ y in Ω, ({w ∈ S | f.representative w = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (f.ae_analytic_fibreMultiplicity_eq_encard hn U hU hSU)] with y hy
  rw [hy]

/-- Actual radial-cut areas retain local ANALYTIC multiplicity in the
precise target integral. In particular branch points are not deleted from
any subsequent sheet-level definition. -/
theorem forwardComponent_radial_cut_area_eq_analytic_counted_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    (∫⁻ y in Ω, (MCWDClassification.fibreMultiplicity f.representative C y : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) =
      ENNReal.ofReal (∫ w in C, (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w)^2) := by
  dsimp only
  let U := f.forwardComponent z n
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hCU : connectedComponentIn (((U : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a ⊆
      (U : Set ℂ) := fun w hw => (connectedComponentIn_subset _ _ hw).1.1
  rw [f.counted_target_area_eq_analytic_fibreMultiplicity hn U hUreg hCU Ω]
  exact f.forwardComponent_radial_cut_area_eq_counted_integral hn hz n hΩ hΩk hΩV a R

/-- The actual real Bolsch area is the same analytic-multiplicity target
integral, with finiteness secured before taking toReal. -/
theorem forwardComponent_radial_cut_real_area_eq_analytic_counted_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    (∫ w in C, (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w)^2) =
      (∫⁻ y in Ω, (MCWDClassification.fibreMultiplicity f.representative C y : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal := by
  dsimp only
  rw [f.forwardComponent_radial_cut_area_eq_analytic_counted_integral hn hz n hΩ hΩk hΩV a R]
  exact (ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))).symm

/-- Each actual cut has ONE finite analytic-valence bound for all targets
and all source subsets of its compact closure. The bound may depend on R;
no uniform-in-R assertion or finite-layer premise is supplied. -/
theorem forwardComponent_radial_cut_uniform_analytic_valence
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    ∃ N : ℕ, ∀ S : Set ℂ, S ⊆ closure C → ∀ y : ℂ,
      MCWDClassification.fibreMultiplicity f.representative S y ≤ (N : ℕ∞) := by
  obtain ⟨hK,hKr,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  exact f.exists_uniform_weighted_valence_compact_regular hn hK hKr

end WanderingDynamics.PlaneMeromorphicMap
