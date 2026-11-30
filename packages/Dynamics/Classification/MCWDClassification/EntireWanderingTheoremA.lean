module
public import MCWDClassification.EntireWanderingSimpleConnectivity

@[expose] public section
open Set Filter
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Theorem A(ii) for an entire map and an initially simply connected wandering
domain: every noncoalescing pair has a positive limiting distance, unequal to
the distance at every finite time. -/
theorem wanderingGloballySemiContracting_of_entire_simplyConnected
    (f : PlaneMeromorphicMap) (hent : AnalyticOnNhd ℂ f.representative univ)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (hsc : IsSimplyConnected U)
    (hs : f.WanderingInfinitesimallySemiContracting hU) :
    f.WanderingGloballySemiContracting hU := by
  apply f.wanderingGloballySemiContracting_of_thick hU hs
  apply (f.wanderingEssentiallyThick_iff hU).mpr
  apply (f.wanderingModel hU).essentiallyThick_of_eventually_simplyConnected
  exact Filter.Eventually.of_forall (fun n =>
    f.forwardComponent_simplyConnected_of_entire hent hU hsc
      (f.wanderingBasePoint hU).property n)

/-- Theorem A(iii), with one time threshold for all noncoalescing pairs.
Only initial simple connectivity is assumed; forward simple connectivity is
proved from the actual entire wandering dynamics. -/
theorem wanderingGloballyEventuallyIsometric_of_entire_simplyConnected
    (f : PlaneMeromorphicMap) (hent : AnalyticOnNhd ℂ f.representative univ)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (hsc : IsSimplyConnected U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU) :
    f.WanderingGloballyEventuallyIsometric hU := by
  apply f.wanderingGloballyEventuallyIsometric_of_eventually_simplyConnected hU hi
  exact Filter.Eventually.of_forall (fun n =>
    f.forwardComponent_simplyConnected_of_entire hent hU hsc
      (f.wanderingBasePoint hU).property n)

/-- All three implications of BEFRS19 Theorem A as quoted in the source.
The semi-contracting predicate retains strict inequality at every time; the
eventual-isometry predicate quantifies its threshold before the point pair. -/
theorem entire_simplyConnected_wandering_theoremA
    (f : PlaneMeromorphicMap) (hent : AnalyticOnNhd ℂ f.representative univ)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (hsc : IsSimplyConnected U) :
    (f.WanderingInfinitesimallyContracting hU → f.WanderingGloballyContracting hU) ∧
    (f.WanderingInfinitesimallySemiContracting hU → f.WanderingGloballySemiContracting hU) ∧
    (f.WanderingInfinitesimallyEventuallyIsometric hU →
      f.WanderingGloballyEventuallyIsometric hU) :=
  ⟨f.wanderingGloballyContracting_of_infinitesimallyContracting hU,
    f.wanderingGloballySemiContracting_of_entire_simplyConnected hent hU hsc,
    f.wanderingGloballyEventuallyIsometric_of_entire_simplyConnected hent hU hsc⟩

end WanderingDynamics.PlaneMeromorphicMap
