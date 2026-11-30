module
public import MCWDClassification.MeromorphicSphericalDensity
public import MCWDClassification.MeromorphicRadialCutExhaustion
public import TauCeti.MeasureTheory.Integral.CircleLIntegral
public import Mathlib.Topology.Order.Compact
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Compact regular support bounds the ORIGINAL spherical circle density
by a finite constant. No analytic edge decomposition or length identity is
required, and either original indicator is retained literally. -/
theorem spherical_circle_length_finite_of_compact_regular_support
    (f : PlaneMeromorphicMap) {K S T : Set ℂ} (hK : IsCompact K)
    (hreg : K ⊆ f.regularSet) (hS : S ⊆ K) (c : ℂ) (R : ℝ) :
    TauCeti.circleLIntegral (S.indicator (T.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v)))) c R < ∞ := by
  classical
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  have hc : ContinuousOn δ K :=
    (f.continuousOn_sphericalDeriv_regular_open ⟨f.regularSet,f.isOpen_regularSet⟩ subset_rfl).mono hreg
  obtain ⟨M,hM⟩ := hK.bddAbove_image hc
  have hb (v : ℂ) : S.indicator (T.indicator (fun v => ENNReal.ofReal (δ v))) v ≤
      ENNReal.ofReal (max M 0) := by
    by_cases hvs : v ∈ S
    · by_cases hvt : v ∈ T
      · simp only [indicator_of_mem hvs,indicator_of_mem hvt]
        exact ENNReal.ofReal_le_ofReal ((hM ⟨v,hS hvs,rfl⟩).trans (le_max_left _ _))
      · simp only [indicator_of_mem hvs,indicator_of_notMem hvt]
        exact bot_le
    · simp only [indicator_of_notMem hvs]
      exact bot_le
  apply lt_of_le_of_lt (TauCeti.circleLIntegral_mono_on c R (fun _ v _ => hb v))
  rw [TauCeti.circleLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The literal original radial-cut boundary circleL is finite for EVERY
radius, from the actual compact regular cut closure. No source certificate
or finite-length conclusion is supplied. -/
theorem forwardComponent_compact_target_radial_free_circle_length_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω : Set ℂ}
    (hΩk : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) (R : ℝ) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball 0 R) a
    TauCeti.circleLIntegral ((frontier C ∩ W).indicator (U.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v)))) 0 R < ∞ := by
  dsimp only
  obtain ⟨hK,hreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  exact f.spherical_circle_length_finite_of_compact_regular_support hK hreg
    (inter_subset_left.trans frontier_subset_closure) 0 R
end WanderingDynamics.PlaneMeromorphicMap
