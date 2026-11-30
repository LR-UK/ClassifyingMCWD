module
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Global identity for a constant germ of the normal meromorphic representative. -/
theorem eq_const_of_eventuallyEq (f : PlaneMeromorphicMap) {z c : ℂ}
    (h : f.representative =ᶠ[𝓝 z] fun _ => c) : ∀ w, f.representative w = c := by
  have hm : MeromorphicOn (fun w => f.representative w - c) univ :=
    f.normal.meromorphicOn.sub (MeromorphicOn.const c)
  have hz : meromorphicOrderAt (fun w => f.representative w - c) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w hw
    simp only [hw, sub_self]
  intro w
  have hw := hm.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ z) (mem_univ w) hz
  have he : f.representative =ᶠ[𝓝[≠] w] fun _ => c := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp hw] with v hv
    exact sub_eq_zero.mp hv
  exact ((f.normal (mem_univ w)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    analyticAt_const.meromorphicNFAt |>.mp he).eq_of_nhds

/-- A nonconstant meromorphic function has no constant germ, even though
its normal representative has internal finite values at poles. -/
theorem not_eventually_const (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c) (z : ℂ) :
    ¬ (∀ᶠ w in 𝓝 z, f.representative w = f.representative z) := by
  intro h
  exact hn ⟨f.representative z, f.eq_const_of_eventuallyEq h⟩

/-- Open mapping on every open set of regular points, including critical points. -/
theorem isOpenMap_restrict_regular (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {U : Set ℂ} (hU : IsOpen U) (hreg : U ⊆ f.regularSet) :
    IsOpenMap (fun x : U => f.representative x) := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  have hx := (hreg x.property).eventually_constant_or_nhds_le_map_nhds.resolve_left
    (f.not_eventually_const hn x)
  change 𝓝 (f.representative x) ≤ map (f.representative ∘ Subtype.val) (𝓝 x)
  rw [← map_map, hU.isOpenMap_subtype_val.map_nhds_eq continuous_subtype_val.continuousAt]
  exact hx

end WanderingDynamics.PlaneMeromorphicMap
