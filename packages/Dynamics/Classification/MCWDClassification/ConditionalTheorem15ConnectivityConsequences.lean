module
public import MCWDClassification.ConditionalTheorem15InfinitesimalRigidity
public import MCWDClassification.ConditionalTheorem15CoverTransitions
public import MCWDClassification.ConditionalTheorem15CyclicTower
public import MCWDClassification.ConditionalTheorem15ConnectivitySequences
public import MCWDClassification.ConditionalTheorem15Dynamics
public import MCWDClassification.AnnularPlaneSphereConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Manifold Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Infinitesimal eventual isometry and Lemma6.2 force an eventual
connectivity: the only nonconstant small tail would contain a forbidden2→1
covering transition. -/
theorem conditional15_eventual_connectivity_of_infinitesimallyEventuallyIsometric
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU) :
    ∃ c : ℕ∞, f.HasEventualConnectivity hU c := by
  rcases f.connectivity_trichotomy_of_nonproperBolsch hBolsch htrans hU with htop | hhigh | hsmall
  · exact ⟨⊤,0,fun n _ => htop n⟩
  · obtain ⟨k,_,hk⟩ := hhigh
    exact ⟨k,hk⟩
  · obtain ⟨N,hN⟩ := hsmall
    obtain ⟨M,hM⟩ := (f.wanderingModel hU).infinitesimallyEventuallyIsometric_iff_eventually_covering.mp
      ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hi)
    rcases MCWDClassification.conditional15_small_connectivity_stabilises
      (f.wanderingConnectivity hU) (max N M)
      (fun n hn => hN n (by omega))
      (fun n hn hc => f.wandering_covering_not_connectivity_two_to_one hU n
        (hM n (by omega)).1 (hM n (by omega)).2 hc) with hone | htwo
    · exact ⟨1,hone⟩
    · exact ⟨2,htwo⟩

/-- The thick annular covering tower stabilises globally by cyclic deck
groups, identity preferred lifts and the discrete limiting group. -/
theorem conditional15_globallyEventuallyIsometric_of_thick_eventualConnectivity_two
    (f : PlaneMeromorphicMap) (hDeck : MCWDClassification.AnnularPlaneDeckCyclicity)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (ht : f.WanderingEssentiallyThick hU) (hc : f.HasEventualConnectivity hU 2) :
    f.WanderingGloballyEventuallyIsometric hU := by
  let F := f.wanderingModel hU
  let z : F.U 0 := f.wanderingPointEquiv hU (f.wanderingBasePoint hU) (f.wanderingBasePoint hU)
  obtain ⟨P⟩ := MCWDClassification.nonempty_preferredDiscLift F z
  apply (f.wanderingGloballyEventuallyIsometric_iff hU).mpr
  apply P.conditional15_globallyEventuallyIsometric_of_thick_cyclic_tail
    ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hi)
    ((f.wanderingEssentiallyThick_iff hU).mp ht)
  obtain ⟨N,hN⟩ := hc
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  exact hDeck (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n) (hN n hn) (P.cover n)

/-- Case5's eventual infinite connectivity, with all extra classical inputs
kept explicit. Finite1,2,≥3 tails each force global eventual isometry. -/
theorem conditional15_eventual_infinite_of_local_not_global
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (hDeck : MCWDClassification.AnnularPlaneDeckCyclicity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (ht : f.WanderingEssentiallyThick hU)
    (hng : ¬ f.WanderingGloballyEventuallyIsometric hU) : f.HasEventualConnectivity hU ⊤ := by
  obtain ⟨c,hc⟩ := f.conditional15_eventual_connectivity_of_infinitesimallyEventuallyIsometric hBolsch htrans hU hi
  by_contra htop
  have hct : c ≠ ⊤ := fun h => htop (h ▸ hc)
  obtain ⟨k,rfl⟩ := ENat.ne_top_iff_exists.mp hct
  have hk : 1 ≤ k := by
    obtain ⟨N,hN⟩ := hc
    have h := f.one_le_wanderingConnectivity hU N
    rw [hN N le_rfl] at h
    exact_mod_cast h
  apply hng
  by_cases hk1 : k = 1
  · subst k
    exact f.wanderingGloballyEventuallyIsometric_of_eventualConnectivity_one hU hi hc
  by_cases hk2 : k = 2
  · subst k
    exact f.conditional15_globallyEventuallyIsometric_of_thick_eventualConnectivity_two hDeck hU hi ht hc
  · exact f.wanderingGloballyEventuallyIsometric_of_eventualConnectivity_ge_three_of_nonproperBolsch
      hBolsch htrans hU k (by omega) hc

end WanderingDynamics.PlaneMeromorphicMap
