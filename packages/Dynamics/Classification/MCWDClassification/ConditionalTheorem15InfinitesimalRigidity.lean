module
public import MCWDClassification.ConditionalTheorem15ClassicalInputs
public import MCWDClassification.MeromorphicConnectivityOne

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Manifold Topology
namespace MCWDClassification.HyperbolicSystem

/-- Eventual biholomorphic restrictions have unit distortion at every point,
with a common time threshold. -/
theorem conditional15_infinitesimallyEventuallyIsometric_of_conformal_tail
    (F : HyperbolicSystem)
    (h : ∀ᶠ n in atTop, ∃ E : F.U n ≃ₜ F.U (n+1),
      (E : _ → _) = F.map n ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm) : F.InfinitesimallyEventuallyIsometric := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨N,fun n hn z => ?_⟩
  obtain ⟨E,he,hh,_⟩ := hN n hn
  unfold distortion
  rw [←he]
  exact hyperbolicDistortion_eq_one_of_covering _ _ hh
    (covering_of_proper_open_holomorphic_localHomeomorph E.isProperMap hh E.isLocalHomeomorph) _

/-- The two infinitesimal types cannot hold simultaneously. -/
theorem conditional15_not_contracting_of_eventuallyIsometric
    (F : HyperbolicSystem) (hi : F.InfinitesimallyEventuallyIsometric) :
    ¬ F.InfinitesimallyContracting := by
  intro hc
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨N,hN⟩ := hi
  have hs : Summable (fun n => 1-F.distortion n z) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    rw [hN n (by simpa only [Finset.mem_range,not_lt] using hn) z,sub_self]
  exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs

/-- Infinitely many strict defects exclude an eventual unit-distortion tail. -/
theorem conditional15_not_semicontracting_of_eventuallyIsometric
    (F : HyperbolicSystem) (hi : F.InfinitesimallyEventuallyIsometric) :
    ¬ F.InfinitesimallySemiContracting := by
  intro hs
  let z : F.U 0 := Classical.choice inferInstance
  obtain ⟨N,hN⟩ := hi
  obtain ⟨n,hn,hnN⟩ := (hs z).2.exists_notMem_finite (Finset.finite_toSet (Finset.range N))
  have hge : N ≤ n := by simpa only [Finset.mem_coe,Finset.mem_range,not_lt] using hnN
  change F.distortion n z < 1 at hn
  rw [hN n hge z] at hn
  exact (lt_irrefl _) hn

end MCWDClassification.HyperbolicSystem
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Finite eventual connectivity≥3 forces infinitesimal eventual isometry
by the proper equal-connectivity RH branch. -/
theorem wanderingInfinitesimallyEventuallyIsometric_of_eventualConnectivity_ge_three
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (k : ℕ) (hk : 3 ≤ k)
    (hc : f.HasEventualConnectivity hU k) : f.WanderingInfinitesimallyEventuallyIsometric hU := by
  apply (f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mpr
  apply MCWDClassification.HyperbolicSystem.conditional15_infinitesimallyEventuallyIsometric_of_conformal_tail
  obtain ⟨N,hN⟩ := hc
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  exact f.forwardComponentMap_conformal_of_equal_finite_connectivity_of_nonproperBolsch
    hBolsch htrans hU.nonconstant (hU.1.subset_fatouSet (f.wanderingBasePoint hU).property)
    n k hk (hN n hn) (hN (n+1) (by omega))

end WanderingDynamics.PlaneMeromorphicMap


