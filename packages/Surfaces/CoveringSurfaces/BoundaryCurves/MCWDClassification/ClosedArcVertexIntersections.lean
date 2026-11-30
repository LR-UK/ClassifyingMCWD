module
public import MCWDClassification.RealChartClosedArcGeometry
public import Mathlib.Topology.Connected.Basic

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- A connected piece avoiding the frontier of a closed patch cannot
leave its interior after meeting that interior. This is the ordinary
connected-set separation argument used when subdividing actual patches. -/
theorem preconnected_subset_interior_of_avoiding_frontier
    {K : Type*} [TopologicalSpace K] {S A : Set K}
    (hS : IsPreconnected S) (hA : IsClosed A)
    (havoid : Disjoint S (frontier A)) (hmeet : (S ∩ interior A).Nonempty) :
    S ⊆ interior A := by
  have hsub : S ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases ha : x ∈ A
    · left
      by_contra hni
      have hfr : x ∈ frontier A := by
        rw [frontier,hA.closure_eq]
        exact ⟨ha,hni⟩
      exact disjoint_left.mp havoid hx hfr
    · exact Or.inr ha
  exact hS.subset_left_of_subset_union isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub hmeet

/-- After all patch frontiers have been included in the finite vertex set,
connected open subarc interiors are equal or disjoint. This handles
cross-patch overlap without assuming endpoint-only intersections. -/
theorem arc_interiors_eq_or_disjoint_of_frontier_vertices
    {K : Type*} [TopologicalSpace K] {A B V : Set K}
    (hA : IsClosed A) (hB : IsClosed B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hfA : frontier A ⊆ V) (hfB : frontier B ⊆ V)
    (hvA : Disjoint (interior A) V) (hvB : Disjoint (interior B) V) :
    interior A = interior B ∨ Disjoint (interior A) (interior B) := by
  by_cases hmeet : (interior A ∩ interior B).Nonempty
  · left
    apply Subset.antisymm
    · exact preconnected_subset_interior_of_avoiding_frontier hcA hB
        (hvA.mono_right hfB) hmeet
    · exact preconnected_subset_interior_of_avoiding_frontier hcB hA
        (hvB.mono_right hfA) (by simpa only [inter_comm] using hmeet)
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet))

/-- Closed subarcs whose interiors are dense in their carriers are either
the SAME actual carrier or meet only in the designated vertex set. Thus a
finite deduplication can preserve the actual frontier instead of replacing
it by polygonal segments. -/
theorem closed_arcs_eq_or_inter_subset_vertices
    {K : Type*} [TopologicalSpace K] {A B V : Set K}
    (hA : IsClosed A) (hB : IsClosed B)
    (hcA : IsPreconnected (interior A)) (hcB : IsPreconnected (interior B))
    (hfA : frontier A ⊆ V) (hfB : frontier B ⊆ V)
    (hvA : Disjoint (interior A) V) (hvB : Disjoint (interior B) V)
    (hdA : closure (interior A) = A) (hdB : closure (interior B) = B) :
    A = B ∨ A ∩ B ⊆ V := by
  rcases arc_interiors_eq_or_disjoint_of_frontier_vertices hA hB hcA hcB hfA hfB hvA hvB
    with heq | hdis
  · exact Or.inl (hdA.symm.trans ((congrArg closure heq).trans hdB))
  · right
    intro x hx
    by_contra hxV
    have hxiA : x ∈ interior A := by
      by_contra hni
      exact hxV (hfA (by rw [frontier,hA.closure_eq];exact ⟨hx.1,hni⟩))
    have hxiB : x ∈ interior B := by
      by_contra hni
      exact hxV (hfB (by rw [frontier,hB.closure_eq];exact ⟨hx.2,hni⟩))
    exact disjoint_left.mp hdis hxiA hxiB

/-- The actual inverse-chart closed interval is the closure of its open
interior. This supplies the carrier-density input above from the SAME
charts, rather than assuming an abstract arc regularity certificate. -/
theorem real_chart_closed_arc_closure_interior
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (e : OpenPartialHomeomorph K ℝ) (a b : ℝ) (hab : a < b)
    (hI : Icc a b ⊆ e.target) :
    closure (interior (e.symm '' Icc a b)) = e.symm '' Icc a b := by
  obtain ⟨_,hclosed,_,hint,_,_⟩ := real_chart_closed_interval_arc_geometry e a b hab hI
  rw [hint]
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) hclosed
  · have hc : ContinuousOn e.symm (closure (Ioo a b)) := by
      rw [closure_Ioo hab.ne]
      exact e.symm.continuousOn.mono hI
    simpa only [closure_Ioo hab.ne] using hc.image_closure
end MCWDClassification
