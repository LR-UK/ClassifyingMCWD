module
public import MCWDClassification.ConditionalTheorem15FiniteConnectivity
public import MCWDClassification.MeromorphicConnectivityOne
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Manifold Topology
namespace MCWDClassification

/-- A connected covering of a simply connected target is injective.
This is the elementary lifting argument used in the source proof of1.5;
normality of the covering is not assumed. -/
theorem conditional15_covering_into_simplyConnected_injective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] [Nonempty X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {p : X → Y} (hp : IsCoveringMap p) :
    Injective p := by
  let a : X := Classical.choice inferInstance
  obtain ⟨s, ⟨hs0, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (p a) a rfl
  have hsp : (s : Y → X) ∘ p = id := by
    apply hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun x => congrFun hs (p x)) a hs0
  exact (show LeftInverse s p from fun x => congrFun hsp x).injective

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The source proof's forbidden doubly-connected to simply-connected
covering transition. Simple-connectivity gives a homeomorphism, hence
properness; the already proved global RH formula then contradicts2→1.
This uses no conditional Bolsch proposition. -/
theorem wandering_covering_not_connectivity_two_to_one
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U) (n : ℕ)
    (hc : IsCoveringMap ((f.wanderingModel hU).map n))
    (hs : Surjective ((f.wanderingModel hU).map n))
    (hsource : f.wanderingConnectivity hU n = 2) :
    f.wanderingConnectivity hU (n+1) ≠ 1 := by
  intro htarget
  let F := f.wanderingModel hU
  let : SimplyConnectedSpace (F.U (n+1)) :=
    f.wanderingComponent_simplyConnected_of_connectivity_eq_one hU (n+1) htarget
  let : LocallyPathConnectedSpace (F.U (n+1)) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (F.U (n+1))
  have hinj : Injective (F.map n) :=
    MCWDClassification.conditional15_covering_into_simplyConnected_injective hc
  let E : F.U n ≃ₜ F.U (n+1) :=
    (Equiv.ofBijective (F.map n) ⟨hinj, hs⟩).toHomeomorphOfContinuousOpen
      hc.continuous hc.isOpenMap
  have hp : IsProperMap (F.map n) := E.isProperMap
  let z := (f.wanderingBasePoint hU : ℂ)
  have hz : z ∈ f.fatouSet := hU.1.subset_fatouSet (f.wanderingBasePoint hU).property
  let V := f.forwardComponent z n
  let W := f.forwardComponent z (n+1)
  have hm : MapsTo f.representative V W := fun x hx => (F.map n ⟨x,hx⟩).property
  have hf : DifferentiableOn ℂ f.representative V := by
    intro x hx
    exact (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0).differentiableAt.differentiableWithinAt
  have hi : InjOn f.representative (V : Set ℂ) := by
    intro x hx y hy he
    exact congrArg Subtype.val (hinj (show F.map n ⟨x,hx⟩ = F.map n ⟨y,hy⟩ from Subtype.ext he))
  have hr0 : MCWDClassification.totalRamification f.representative (V : Set ℂ) = 0 :=
    (MCWDClassification.totalRamification_eq_zero_iff_deriv_ne_zero
      (hf.analyticOnNhd V.isOpen)).mpr (fun x hx => TauCeti.deriv_ne_zero_of_injOn hf V.isOpen hi hx)
  obtain ⟨d, r, hd, _, hr, _, _, _, hRH⟩ :=
    MCWDClassification.proper_holomorphic_global_connectivity_riemann_hurwitz V W
      (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hU.nonconstant hz n))
      (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hU.nonconstant hz (n+1))) hm hf hp hc.isOpenMap
  have hUfin : MCWDClassification.sphereConnectivity (V : Set ℂ) < ⊤ := by
    change f.wanderingConnectivity hU n < ⊤
    rw [hsource]
    exact ENat.natCast_lt_top 2
  have heq := hRH hUfin
  change ((f.wanderingConnectivity hU n).toNat : ℤ) - 2 =
    (d : ℤ) * ((f.wanderingConnectivity hU (n+1)).toNat - 2) + r at heq
  rw [hsource, htarget] at heq
  have hrnat : r = 0 := by exact_mod_cast (hr.symm.trans hr0)
  norm_num [hrnat] at heq
  omega

end WanderingDynamics.PlaneMeromorphicMap

