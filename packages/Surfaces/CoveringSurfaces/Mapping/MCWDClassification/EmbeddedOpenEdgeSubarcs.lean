module
public import MCWDClassification.FiniteEmbeddedArcVertexSubdivision
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A strict subarc of an actual embedded OPEN unit edge is still open in
the same carrier space, including when the CLOSED arc starts at a genuine
carrier boundary. Compact end pieces, rather than ambient arc interior,
prove openness. -/
theorem isOpen_embedded_unit_subarc
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (γ : ℝ → K) (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (ho : IsOpen (γ '' Ioo 0 1)) {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) :
    IsOpen (γ '' Ioo p q) := by
  have hp1 : p ≤ 1 := hpq.le.trans hq
  have hq0 : 0 ≤ q := hp.trans hpq.le
  have hleft : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hp1
  have hright : Icc q (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hq0 le_rfl
  have hcl : IsClosed (γ '' Icc 0 p) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono hleft)).isClosed
  have hcr : IsClosed (γ '' Icc q 1) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono hright)).isClosed
  have heq : γ '' Ioo p q = (γ '' Ioo 0 1) \ ((γ '' Icc 0 p) ∪ (γ '' Icc q 1)) := by
    apply Subset.antisymm
    · rintro x ⟨t,ht,rfl⟩
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hp ht.1,lt_of_lt_of_le ht.2 hq⟩
      refine ⟨⟨t,htI,rfl⟩,?_⟩
      rintro (⟨s,hs,he⟩ | ⟨s,hs,he⟩)
      · have hst := hi (hleft hs) (Ioo_subset_Icc_self htI) he
        exact (not_lt_of_ge (hst ▸ hs.2)) ht.1
      · have hst := hi (hright hs) (Ioo_subset_Icc_self htI) he
        exact (not_lt_of_ge (hst ▸ hs.1)) ht.2
    · rintro x ⟨⟨t,ht,rfl⟩,hnot⟩
      refine ⟨t,⟨?_,?_⟩,rfl⟩
      · by_contra h
        exact hnot (Or.inl ⟨t,⟨ht.1.le,le_of_not_gt h⟩,rfl⟩)
      · by_contra h
        exact hnot (Or.inr ⟨t,⟨le_of_not_gt h,ht.2.le⟩,rfl⟩)
  rw [heq]
  exact ho.sdiff (hcl.union hcr)

/-- Finite vertex cuts of an ACTUAL embedded arc retain open subedges,
actual parameters and exact closed/open covers. This is the boundary-aware
input to finite carrier deduplication, not an assumed finite graph. -/
theorem finite_explicit_open_unit_arc_vertex_subdivision
    {K : Type*} [TopologicalSpace K] [T2Space K]
    (γ : ℝ → K) (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (ho : IsOpen (γ '' Ioo 0 1))
    (V : Set K) (hV : V.Finite) (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V) :
    ∃ E : Finset (ℝ × ℝ),
      (∀ q ∈ E,0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
        ContinuousOn γ (Icc q.1 q.2) ∧ InjOn γ (Icc q.1 q.2) ∧
        IsOpen (γ '' Ioo q.1 q.2) ∧ γ q.1 ∈ V ∧ γ q.2 ∈ V ∧
        Disjoint (γ '' Ioo q.1 q.2) V) ∧
      (⋃ q ∈ E,γ '' Icc q.1 q.2) = γ '' Icc 0 1 ∧
      (⋃ q ∈ E,γ '' Ioo q.1 q.2) = (γ '' Icc 0 1) \ V ∧
      ∀ q ∈ E,∀ p ∈ E,q ≠ p → Disjoint (γ '' Ioo q.1 q.2) (γ '' Ioo p.1 p.2) := by
  obtain ⟨E,hE,hcc,hoo,hdis⟩ := finite_embedded_arc_subdivision_at_vertices γ hi V hV h0 h1
  refine ⟨E,?_,hcc,hoo,hdis⟩
  intro q hq
  rcases hE q hq with ⟨hp,hpq,hq1,hv0,hv1,havoid⟩
  have hs : Icc q.1 q.2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp hq1
  exact ⟨hp,hpq,hq1,hc.mono hs,hi.mono hs,
    isOpen_embedded_unit_subarc γ hc hi ho hp hpq hq1,hv0,hv1,havoid⟩
end MCWDClassification
