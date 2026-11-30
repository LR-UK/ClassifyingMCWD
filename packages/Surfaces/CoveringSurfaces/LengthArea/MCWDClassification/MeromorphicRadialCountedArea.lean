module
public import MCWDClassification.SphericalCountedAreaReal
public import MCWDClassification.MeromorphicRadialCutArea
public import MCWDClassification.MeromorphicRadialCutExhaustion

@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual marked radial-cut area I(R) is the multiplicity-counted
unit-sphere target area. Source integrability and target membership are
derived from the actual cut and compact-target hypotheses, not assumed. -/
theorem forwardComponent_radial_cut_area_eq_counted_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    (∫⁻ y in Ω, ({w ∈ C | f.representative w = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2)) =
      ENNReal.ofReal (∫ w in C, (NoWanderingDomains.sphericalDeriv
        (FunctionTheory.meromorphicSphereValue f.representative) w)^2) := by
  let U := f.forwardComponent z n
  let W := (U : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  have hCU : C ⊆ (U : Set ℂ) := fun w hw => (connectedComponentIn_subset _ _ hw).1.1
  have hmap : MapsTo f.representative C Ω := fun w hw => (connectedComponentIn_subset _ _ hw).1.2
  have hI := (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.2.mono_set
    (subset_closure : C ⊆ closure C)
  exact f.counted_spherical_integral_on_target_eq_ofReal_area hn U hUreg hC.measurableSet hCU
    hΩ.measurableSet hmap hI

/-- The real I(R) used by the retained Bolsch length-area sequence equals
the actual counted target integral's toReal, with its finiteness already
proved by the preceding ofReal identity. -/
theorem forwardComponent_radial_cut_real_area_eq_counted_integral
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    (∫ w in C, (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w)^2) =
      (∫⁻ y in Ω, ({w ∈ C | f.representative w = y}.encard : ℝ≥0∞) *
        ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal := by
  dsimp only
  rw [f.forwardComponent_radial_cut_area_eq_counted_integral hn hz n hΩ hΩk hΩV a R]
  exact (ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))).symm

end WanderingDynamics.PlaneMeromorphicMap
