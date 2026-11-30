module
public import MCWDClassification.IsolatedInfinityFiniteBoundary
public import MCWDClassification.ConnectedSectorOccupation
public import MCWDClassification.MeromorphicNonproperInfinityCluster
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
@[expose] public section
noncomputable section
open Set Function Bornology Metric
open scoped OnePoint
namespace MCWDClassification

/-- An actual unbounded plane set with bounded frontier contains the
WHOLE exterior of a sufficiently large round ball. Existing TauCeti
exterior connectedness and actual frontier avoidance derive occupancy;
no exterior containment or local singularity classification is assumed. -/
theorem exterior_ball_subset_of_unbounded_bounded_frontier
    {U : Set ℂ} (hUnb : ¬ IsBounded U)
    (hF : IsBounded (frontier U)) :
    ∃ R : ℝ,0 < R ∧ (closedBall (0 : ℂ) R)ᶜ ⊆ U := by
  obtain ⟨R,hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hF
  let S := max R 1
  have hS : (0 : ℝ) < S := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFS : frontier U ⊆ closedBall (0 : ℂ) S := hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  have hAvoid : Disjoint (closedBall (0 : ℂ) S)ᶜ (frontier U) :=
    disjoint_left.mpr (fun _ hx hxF => hx (hFS hxF))
  have hExt := TauCeti.isPreconnected_compl_closedBall (by simp : 1 < Module.rank ℝ ℂ) (0 : ℂ) S
  have hMeet : ((closedBall (0 : ℂ) S)ᶜ ∩ U).Nonempty := by
    by_contra h
    apply hUnb
    apply isBounded_closedBall.subset
    intro z hz
    by_contra hzB
    exact h ⟨z,hzB,hz⟩
  obtain ⟨z,hzB,hzU⟩ := hMeet
  rcases preconnected_frontier_avoidance_dichotomy hExt hAvoid with h | h
  · exact ⟨S,hS,h.trans interior_subset⟩
  · exact False.elim ((interior_subset (h hzB)) hzU)

/-- Actual spherical boundary membership at infinity forces the plane
source to be unbounded. This uses compactness of the planar closure in
the bounded case, with infinity kept explicitly. -/
theorem not_isBounded_of_infty_mem_frontier_coe_image
    {U : Set ℂ}
    (hInf : (∞ : OnePoint ℂ) ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' U)) :
    ¬ IsBounded U := by
  intro hB
  have hK : IsCompact (closure U) := hB.isCompact_closure
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closure U) :=
    (hK.image OnePoint.continuous_coe).isClosed
  have hcl : closure (((↑) : ℂ → OnePoint ℂ) '' U) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' closure U :=
    closure_minimal (image_mono subset_closure) hclosed
  exact OnePoint.infty_notMem_image_coe (hcl (frontier_subset_closure hInf))

/-- The geometric isolated-infinity branch of Bolsch's proof: infinity
is an actual source-boundary point but not an accumulation point of the
FINITE source frontier, so the whole exterior ball lies in the source.
The subsequent essential-singularity/Picard step remains separate. -/
theorem exterior_ball_subset_of_isolated_infinity_boundary
    {U : Set ℂ}
    (hInf : (∞ : OnePoint ℂ) ∈ frontier (((↑) : ℂ → OnePoint ℂ) '' U))
    (hIso : (∞ : OnePoint ℂ) ∉ closure (((↑) : ℂ → OnePoint ℂ) '' frontier U)) :
    ∃ R : ℝ,0 < R ∧ (closedBall (0 : ℂ) R)ᶜ ⊆ U :=
  exterior_ball_subset_of_unbounded_bounded_frontier
    (not_isBounded_of_infty_mem_frontier_coe_image hInf)
    (finite_frontier_compact_bounded_of_infinity_not_accumulation U hIso).2

end MCWDClassification

namespace WanderingDynamics.PlaneMeromorphicMap
/-- The SAME exterior containment for the actual nonproper Fatou source.
The source-boundary infinity witness is derived from nonproperness by the
already checked finite-point cluster exclusion. No Picard premise. -/
theorem nonproper_forwardComponent_exterior_of_isolated_infinity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n))
    (hIso : (∞ : OnePoint ℂ) ∉ closure (((↑) : ℂ → OnePoint ℂ) '' frontier
      (f.forwardComponent z n : Set ℂ))) :
    ∃ R : ℝ,0 < R ∧ (closedBall (0 : ℂ) R)ᶜ ⊆ (f.forwardComponent z n : Set ℂ) := by
  obtain ⟨hInf,_⟩ := f.nonproper_forwardComponent_infinity_cluster hn hz n hnp
  exact MCWDClassification.exterior_ball_subset_of_isolated_infinity_boundary
    hInf hIso
end WanderingDynamics.PlaneMeromorphicMap
