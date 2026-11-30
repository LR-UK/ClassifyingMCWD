module
public import MCWDClassification.ConditionalFatouConnectivity
public import MCWDClassification.MeromorphicGlobalBehaviour
public import MCWDClassification.MeromorphicLocalIsometry
public import MCWDClassification.ConformalSystemIsometries
public import MCWDClassification.EventualCoverings

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Manifold Topology
namespace MCWDClassification

/-- An ambient biholomorphism on two open plane domains induces the actual
biholomorphism of their submanifold types. Both inverse regularity and the
underlying map are retained. -/
theorem conditional15_open_domain_conformal_homeomorph
    (U V : TopologicalSpace.Opens ℂ) (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : e.source = U) (ht : e.target = V)
    (hh : DifferentiableOn ℂ e U) (hi : DifferentiableOn ℂ e.symm V) :
    ∃ E : U ≃ₜ V,
      (∀ x : U, (E x : ℂ) = e x) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm := by
  let E : U ≃ₜ V := (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr ht))
  refine ⟨E, fun _ => rfl, ?_, ?_⟩
  · apply (mdifferentiable_subtypeVal_comp_iff V _).mp
    intro x
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : U => e z) x
    apply mdifferentiableAt_subtype_iff.mpr
    exact ((hh x x.property).differentiableAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt
  · apply (mdifferentiable_subtypeVal_comp_iff U _).mp
    intro x
    change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : V => e.symm z) x
    apply mdifferentiableAt_subtype_iff.mpr
    exact ((hi x x.property).differentiableAt (V.isOpen.mem_nhds x.property)).mdifferentiableAt
end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The finite equal-connectivity (at least three) branch in the author's
authorised direct Bolsch proof route. Properness follows from the explicitly
conditional nonproper branch; the conformal conclusion uses proved global RH. -/
theorem forwardComponentMap_conformal_of_equal_finite_connectivity_of_nonproperBolsch
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n k : ℕ) (hk : 3 ≤ k)
    (hU : MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) = k)
    (hV : MCWDClassification.sphereConnectivity (f.forwardComponent z (n+1) : Set ℂ) = k) :
    ∃ E : f.forwardComponent z n ≃ₜ f.forwardComponent z (n+1),
      (E : _ → _) = f.forwardComponentMap hn hz n ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm := by
  let U := f.forwardComponent z n
  let V := f.forwardComponent z (n+1)
  have hm : MapsTo f.representative U V := fun x hx =>
    (f.forwardComponentMap hn hz n ⟨x,hx⟩).property
  have hf : DifferentiableOn ℂ f.representative U := by
    intro x hx
    exact (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0).differentiableAt.differentiableWithinAt
  have hp := f.forwardComponentMap_isProperMap_of_finite_connectivity_of_nonproperBolsch
    hBolsch htrans hn hz n (by rw [hU]; exact ENat.natCast_ne_top k)
    (by rw [hV]; exact_mod_cast hk)
  obtain ⟨e, hs, ht, he, hh, hi⟩ :=
    MCWDClassification.proper_holomorphic_equal_finite_connectivity_conformal U V
      (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz n))
      (f.isConnected_fatouComponent (f.iterate_mem_fatouSet hn hz (n+1))) hm hf hp
      (f.forwardComponentMap_isOpenMap hn hz n) k hk hU hV
  obtain ⟨E, hE, hEh, hEi⟩ :=
    MCWDClassification.conditional15_open_domain_conformal_homeomorph U V e hs ht hh hi
  refine ⟨E, ?_, hEh, hEi⟩
  funext x
  apply Subtype.ext
  exact (hE x).trans (congrFun he x)

/-- Eventual finite connectivity at least three forces a single global
isometry threshold, conditionally only on the remaining nonproper Bolsch input. -/
theorem wanderingGloballyEventuallyIsometric_of_eventualConnectivity_ge_three_of_nonproperBolsch
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) (k : ℕ) (hk : 3 ≤ k)
    (hc : f.HasEventualConnectivity hU k) : f.WanderingGloballyEventuallyIsometric hU := by
  apply (f.wanderingGloballyEventuallyIsometric_iff hU).mpr
  apply MCWDClassification.HyperbolicSystem.globallyEventuallyIsometric_of_eventually_conformal_isomorphism
  obtain ⟨N, hN⟩ := hc
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  exact f.forwardComponentMap_conformal_of_equal_finite_connectivity_of_nonproperBolsch
    hBolsch htrans hU.nonconstant
    (hU.1.subset_fatouSet (f.wanderingBasePoint hU).property) n k hk
    (hN n hn) (hN (n+1) (by omega))

end WanderingDynamics.PlaneMeromorphicMap





