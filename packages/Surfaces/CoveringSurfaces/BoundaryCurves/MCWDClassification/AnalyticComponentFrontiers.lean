module
public import MCWDClassification.RegularCoordinateCurvePlaques
public import MCWDClassification.CompactFrontierSeparation
public import MCWDClassification.AnalyticArcCountableCharts
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- The component of an open set is the same component of the complement
of its frontier. This reuses the proved frontier separation lemma. -/
theorem connectedComponentIn_open_eq_compl_frontier
    {X : Type*} [TopologicalSpace X] {F : Set X} (hF : IsOpen F)
    {a : X} (ha : a ∈ F) :
    connectedComponentIn F a = connectedComponentIn (frontier F)ᶜ a := by
  have hav : a ∈ (frontier F)ᶜ := fun h => h.2 (hF.interior_eq.symm ▸ ha)
  apply Subset.antisymm
  · apply connectedComponentIn_mono a
    intro x hx hxf
    exact hxf.2 (hF.interior_eq.symm ▸ hx)
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hav)
      ((connectedComponentIn_compl_frontier_subset_interior F
        (hF.interior_eq.symm ▸ ha)).trans interior_subset)

/-- A regular analytic-arc coordinate supplies the already formalised
actual two-sided plaques after a fixed rotation of its target axis. -/
theorem nonempty_twoSidedCurvePlaque_of_regular_analytic_arc
    {S : Set ℂ} {p : ℂ} (harc : FunctionTheory.HasRegularAnalyticArcAt S p) :
    Nonempty (TwoSidedCurvePlaque S p) := by
  obtain ⟨e, hp, _, _, hzero, haxis⟩ := harc
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := e.trans R.toOpenPartialHomeomorph
  have hpq : p ∈ q.source := ⟨hp, mem_univ _⟩
  have hcoord : ∀ w ∈ q.source, w ∈ S ↔ (q w).im = (q p).im := by
    intro w hw
    change w ∈ S ↔ (Complex.I * e w).im = (Complex.I * e p).im
    simpa [Complex.mul_im, hzero] using haxis w hw.1
  exact nonempty_twoSidedCurvePlaque_of_coordinate q S p hpq hcoord

/-- If the frontier of an open set is locally an analytic arc, the SAME
arc is the local frontier of each component which approaches it. This is
the actual boundary-subdivision step, with no global separation assumption
on the arc and no choice of an occupied side. -/
theorem hasRegularAnalyticArcAt_frontier_connectedComponentIn
    {F : Set ℂ} (hF : IsOpen F) (a : ℂ) {p : ℂ}
    (hp : p ∈ frontier (connectedComponentIn F a))
    (harc : FunctionTheory.HasRegularAnalyticArcAt (frontier F) p) :
    FunctionTheory.HasRegularAnalyticArcAt (frontier (connectedComponentIn F a)) p := by
  have hCn : (connectedComponentIn F a).Nonempty := by
    by_contra hn
    have he : connectedComponentIn F a = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [he] at hp
  have ha : a ∈ F := connectedComponentIn_nonempty_iff.mp hCn
  have heq := connectedComponentIn_open_eq_compl_frontier hF ha
  have hsub : frontier (connectedComponentIn F a) ⊆ frontier F := by
    rw [heq]
    exact frontier_component_compl_subset isClosed_frontier a
  obtain ⟨P⟩ := nonempty_twoSidedCurvePlaque_of_regular_analytic_arc harc
  have hpD : p ∈ frontier (connectedComponentIn (frontier F)ᶜ a) := heq ▸ hp
  have hprop := P.frontier_propagates isClosed_frontier hpD
  rw [← heq] at hprop
  apply hasRegularAnalyticArcAt_congr_nhds harc
  filter_upwards [P.neighborhood_open.mem_nhds P.mem_neighborhood] with w hw
  exact ⟨fun h => hprop ⟨h, hw⟩, fun h => hsub h⟩

/-- Intersecting with an open neighbourhood does not change the local
frontier germ, so its actual analytic arc chart restricts unchanged. -/
theorem hasRegularAnalyticArcAt_frontier_inter_open
    {F V : Set ℂ} {p : ℂ} (hV : IsOpen V) (hpV : p ∈ V)
    (harc : FunctionTheory.HasRegularAnalyticArcAt (frontier F) p) :
    FunctionTheory.HasRegularAnalyticArcAt (frontier (F ∩ V)) p := by
  apply hasRegularAnalyticArcAt_congr_nhds harc
  filter_upwards [hV.mem_nhds hpV] with q hqV
  have h := Set.ext_iff.mp (frontier_inter_open_inter (s := F) hV) q
  simpa only [mem_inter_iff, hqV, and_true] using h.symm

end MCWDClassification
