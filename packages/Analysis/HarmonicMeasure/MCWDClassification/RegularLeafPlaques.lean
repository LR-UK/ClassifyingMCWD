module
public import MCWDClassification.RegularPotentialConnectedFibres

@[expose] public section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A connected local fibre through a point is exactly the intersection
of its global connected level component with the chosen neighbourhood. -/
theorem levelComponent_inter_eq_connected_fibre
    {X Y : Type*} [TopologicalSpace X] (u : X → Y) (V : Set X) (x : X)
    (hx : x ∈ V) (hc : IsPreconnected ({y | u y = u x} ∩ V)) :
    levelComponent u x ∩ V = {y | u y = u x} ∩ V := by
  apply Subset.antisymm
  · exact inter_subset_inter_left V (levelComponent_subset u x)
  · have hs : {y | u y = u x} ∩ V ⊆ levelComponent u x :=
      hc.subset_connectedComponentIn (show x ∈ {y | u y = u x} ∩ V from ⟨rfl, hx⟩)
        inter_subset_left
    exact fun y hy => ⟨hs hy, hy.2⟩

/-- The local regular leaf plaque used in Theorem 4.7 (lines 914--918).
The inverse-function neighbourhood has connected horizontal-coordinate
fibres, and the global leaf has exactly that slice inside the neighbourhood. -/
theorem exists_regular_potential_leaf_plaques
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V,
        levelComponent (fun y => (q y).im) x ∩ V = {y | (q y).im = (q x).im} ∩ V ∧
        IsPreconnected (levelComponent (fun y => (q y).im) x ∩ V) := by
  obtain ⟨V, hVo, hzV, hVU, hconn⟩ :=
    exists_regular_potential_connected_fibres q z hq hd U hU hz
  refine ⟨V, hVo, hzV, hVU, ?_⟩
  intro x hx
  have heq := levelComponent_inter_eq_connected_fibre (fun y => (q y).im) V x hx (hconn x)
  exact ⟨heq, heq.symm ▸ hconn x⟩

end MCWDClassification
