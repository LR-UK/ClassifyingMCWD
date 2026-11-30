module
public import MCWDClassification.MeromorphicRadialCutExhaustion
public import MCWDClassification.BolschMovingBoundaryLocalIntegrability

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The measurable ACTUAL spherical length density has finite energy on
every marked radial cut above a compact target piece. This instantiates the
finite-cut hypothesis in the weighted Bolsch theorem from actual map data;
no properness or finite total area is assumed. -/
theorem forwardComponent_target_radial_cut_energy_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) (a : ℂ) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let ρ := U.indicator (fun w => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w))
    Measurable ρ ∧ ∀ R : ℝ,
      (∫⁻ w in connectedComponentIn (W ∩ ball (0 : ℂ) R) a, ρ w ^ 2) ≠ ∞ := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let δ := NoWanderingDomains.sphericalDeriv
    (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
  have hUreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hm : Measurable ρ := f.measurable_regular_spherical_length_density
    (f.forwardComponent z n) hUreg
  have hδ (w : ℂ) : 0 ≤ δ w := norm_nonneg _
  have hρtop (w : ℂ) : ρ w ≠ ∞ := by
    by_cases hw : w ∈ U
    · dsimp [ρ]
      rw [indicator_of_mem hw]
      exact ENNReal.ofReal_ne_top
    · dsimp [ρ]
      rw [indicator_of_notMem hw]
      exact ENNReal.zero_ne_top
  refine ⟨hm, fun R => ?_⟩
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : MeasurableSet C := (hW.inter isOpen_ball).connectedComponentIn.measurableSet
  have hi : IntegrableOn (fun w => δ w ^ 2) C :=
    (f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R).2.2.mono_set
      subset_closure
  have heq (w : ℂ) (hw : w ∈ C) : (ρ w ^ 2).toReal = δ w ^ 2 := by
    have hwU : w ∈ U := (connectedComponentIn_subset _ _ hw).1.1
    simp only [ρ, indicator_of_mem hwU, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hδ w)]
  apply (integrable_toReal_iff (hm.pow_const 2).aemeasurable.restrict
    (Eventually.of_forall (fun w => ENNReal.pow_ne_top (hρtop w)))).mp
  apply hi.congr
  filter_upwards [ae_restrict_mem hC] with w hw
  exact (heq w hw).symm

end WanderingDynamics.PlaneMeromorphicMap
