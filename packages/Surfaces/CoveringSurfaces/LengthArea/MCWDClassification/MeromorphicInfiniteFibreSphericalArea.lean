module
public import MCWDClassification.MeromorphicSphericalMultiplicityArea
public import MCWDClassification.MeromorphicComponentHolomorphic
public import Mathlib.MeasureTheory.Measure.OpenPos
@[expose] public section
noncomputable section
open Set Function MeasureTheory Filter
open scoped ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Analytic AREA TRANSPORT, not a cluster-value theorem: infinitely many
actual source preimages for a.e. point of a nonempty open target force
infinite ACTUAL spherical area, by the checked full noninjective area
formula. The spherical density is strictly positive everywhere. -/
theorem spherical_area_eq_top_of_ae_infinite_fibres
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {V : Set ℂ} (hV : IsOpen V) (hVne : V.Nonempty)
    (hfib : ∀ᵐ y : ℂ, y ∈ V → {z ∈ (U : Set ℂ) | f.representative z = y}.Infinite) :
    (∫⁻ z in (U : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) = ∞ := by
  let M := fun y : ℂ => ({z ∈ (U : Set ℂ) | f.representative z = y}.encard : ℝ≥0∞) *
    ENNReal.ofReal (4/(1+‖y‖^2)^2)
  have hEq : M =ᵐ[volume.restrict V] (fun _ => ∞) := by
    filter_upwards [ae_restrict_of_ae hfib,ae_restrict_mem hV.measurableSet] with y hy hyV
    have hcard : {z ∈ (U : Set ℂ) | f.representative z = y}.encard = ⊤ := Set.encard_eq_top_iff.mpr (hy hyV)
    have hpos : (0 : ℝ) < 4/(1+‖y‖^2)^2 := by positivity
    change ({z ∈ (U : Set ℂ) | f.representative z = y}.encard : ℝ≥0∞) *
      ENNReal.ofReal (4/(1+‖y‖^2)^2) = ∞
    rw [hcard]
    simp only [ENat.toENNReal_top,ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))]
  have hIntegral : (∫⁻ y in V,M y) = ∞ := by
    rw [lintegral_congr_ae hEq,setLIntegral_const]
    exact ENNReal.top_mul (ne_of_gt (hV.measure_pos volume hVne))
  have hWhole : (∫⁻ y,M y) = ∞ := by
    have hle := lintegral_mono_set (μ := volume) (f := M) (subset_univ V)
    rw [hIntegral,MeasureTheory.setLIntegral_univ] at hle
    exact top_unique hle
  rw [f.spherical_area_eq_integral_fibre_count hn U hU U.isOpen.measurableSet (Subset.refl _)]
  exact hWhole

/-- The finite/countable exceptional-value form needed after the cited
single-singularity cluster/Picard theorem. The exceptional null set is
DISCHARGED from countability; no infinite-area conclusion is an input.
This does not assert that nonproperness supplies infinite fibres. -/
theorem spherical_area_eq_top_of_infinite_fibres_off_countable
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet)
    {V E : Set ℂ} (hV : IsOpen V) (hVne : V.Nonempty) (hE : E.Countable)
    (hfib : ∀ y ∈ V \ E,{z ∈ (U : Set ℂ) | f.representative z = y}.Infinite) :
    (∫⁻ z in (U : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)) = ∞ := by
  apply f.spherical_area_eq_top_of_ae_infinite_fibres hn U hU hV hVne
  filter_upwards [hE.ae_notMem (volume : Measure ℂ)] with y hy
  exact fun hyV => hfib y ⟨hyV,hy⟩

/-- The same checked area transport on the ACTUAL Fatou source used in
Bolsch (3.19). Source regularity is derived from valid Fatou orbits. The
remaining classical cluster-value assertion is still explicit support,
not disguised as a proved nonproperness implication. -/
theorem forwardComponent_spherical_area_eq_top_of_infinite_fibres_off_countable
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (z : ℂ) (n : ℕ) {V E : Set ℂ} (hV : IsOpen V) (hVne : V.Nonempty) (hE : E.Countable)
    (hfib : ∀ y ∈ V \ E,
      {w ∈ (f.forwardComponent z n : Set ℂ) | f.representative w = y}.Infinite) :
    (∫⁻ w in (f.forwardComponent z n : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) w)^2)) = ∞ := by
  have hU : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  exact f.spherical_area_eq_top_of_infinite_fibres_off_countable hn (f.forwardComponent z n) hU
    hV hVne hE hfib

end WanderingDynamics.PlaneMeromorphicMap

