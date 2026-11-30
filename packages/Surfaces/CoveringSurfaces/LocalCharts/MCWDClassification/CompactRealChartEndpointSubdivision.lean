module
public import MCWDClassification.CompactRealChartClosedArcCover
public import MCWDClassification.RealChartFiniteVertexSubdivision

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- A compact Hausdorff carrier with actual local real charts has a finite
family of ACTUAL closed embedded subarcs covering exactly that carrier.
After cutting at all patch endpoints and deduplicating equal carriers,
distinct subarcs have disjoint relative interiors and meet only in a
finite vertex set. This does not assert the subsequent valence-two graph
classification. Parameters, endpoints, and carriers are retained. -/
theorem finite_real_chart_subarcs_with_endpoint_only_intersections_containing_vertices
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source)
    (W : Finset K) :
    ∃ (V : Finset K) (F : Finset (Set K)),
      (⋃ A ∈ F, A) = univ ∧
      (∀ A ∈ F, IsCompact A ∧ IsClosed A ∧ IsPreconnected (interior A) ∧
        closure (interior A) = A ∧ Disjoint (interior A) (V : Set K) ∧
        frontier A ⊆ (V : Set K) ∧
        ∃ (γ : ℝ → K) (p q : ℝ), p < q ∧
          ContinuousOn γ (Icc p q) ∧ InjOn γ (Icc p q) ∧
          A = γ '' Icc p q ∧ interior A = γ '' Ioo p q ∧
          frontier A = {γ p,γ q} ∧ γ p ≠ γ q ∧ γ p ∈ V ∧ γ q ∈ V) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B →
        Disjoint (interior A) (interior B) ∧ A ∩ B ⊆ (V : Set K)) ∧ W ⊆ V := by
  classical
  obtain ⟨s,e,a,b,hbase,_,_,hcover⟩ := finite_closed_real_chart_arc_cover K hcharts
  let γ : K → ℝ → K := fun x t => (e x).symm (a x+(b x-a x)*t)
  have hp (x : K) := real_chart_closed_interval_unit_parameterisation (e x) (a x) (b x)
    ((hbase x).2.1.trans (hbase x).2.2.1) (hbase x).2.2.2
  have hzero (x : K) : γ x 0 = (e x).symm (a x) := (hp x).2.2.1
  have hone (x : K) : γ x 1 = (e x).symm (b x) := (hp x).2.2.2.1
  let V : Finset K := W ∪ (s.image (fun x => γ x 0) ∪ s.image (fun x => γ x 1))
  have hv0 (x : {x // x ∈ s}) : (e x).symm (a x) ∈ (V : Set K) := by
    rw [←hzero]
    exact Finset.mem_union_right W (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,x.property,rfl⟩))
  have hv1 (x : {x // x ∈ s}) : (e x).symm (b x) ∈ (V : Set K) := by
    rw [←hone]
    exact Finset.mem_union_right W (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,x.property,rfl⟩))
  have hsplit (x : {x // x ∈ s}) := finite_real_chart_subdivision_at_vertices
    (e x) (a x) (b x) ((hbase x).2.1.trans (hbase x).2.2.1)
    (hbase x).2.2.2 (V : Set K) V.finite_toSet (hv0 x) (hv1 x)
  choose E hE hclosed hopen using hsplit
  let F : Finset (Set K) := Finset.univ.biUnion (fun x : {x // x ∈ s} =>
    (E x).image (fun q => γ x '' Icc q.1 q.2))
  have hFmem (A : Set K) : A ∈ F ↔ ∃ x : {x // x ∈ s}, ∃ q ∈ E x, γ x '' Icc q.1 q.2 = A := by
    simp only [F,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  have hcert (A : Set K) (hA : A ∈ F) :
      IsCompact A ∧ IsClosed A ∧ IsPreconnected (interior A) ∧
        closure (interior A) = A ∧ Disjoint (interior A) (V : Set K) ∧
        frontier A ⊆ (V : Set K) ∧
        ∃ (δ : ℝ → K) (p q : ℝ), p < q ∧
          ContinuousOn δ (Icc p q) ∧ InjOn δ (Icc p q) ∧
          A = δ '' Icc p q ∧ interior A = δ '' Ioo p q ∧
          frontier A = {δ p,δ q} ∧ δ p ≠ δ q ∧ δ p ∈ V ∧ δ q ∈ V := by
    obtain ⟨x,q,hq,rfl⟩ := (hFmem A).mp hA
    rcases hE x q hq with ⟨_,hpq,_,hc,hi,hcmp,hcl,hint,hfr,hne,hv0,hv1,hdis,hpre,hdense⟩
    refine ⟨hcmp,hcl,hpre,hdense,hdis,?_,γ x,q.1,q.2,hpq,hc,hi,rfl,hint,hfr,hne,hv0,hv1⟩
    rw [hfr]
    intro y hy
    rcases hy with rfl | hy
    · exact hv0
    · exact (mem_singleton_iff.mp hy) ▸ hv1
  refine ⟨V,F,?_,hcert,?_,?_⟩
  · apply eq_univ_iff_forall.mpr
    intro y
    have hy : y ∈ ⋃ x ∈ s, (e x).symm '' Icc (a x) (b x) := by rw [hcover]; trivial
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    have himage : γ x '' Icc 0 1 = (e x).symm '' Icc (a x) (b x) := (hp x).2.2.2.2.1
    have hy' : y ∈ ⋃ q ∈ E ⟨x,hx⟩, γ x '' Icc q.1 q.2 := by
      rw [hclosed]
      exact himage.symm ▸ hy
    obtain ⟨q,hq,hyq⟩ := mem_iUnion₂.mp hy'
    exact mem_iUnion₂.mpr ⟨γ x '' Icc q.1 q.2,
      (hFmem _).mpr ⟨⟨x,hx⟩,q,hq,rfl⟩,hyq⟩
  · intro A hA B hB hne
    have hca := hcert A hA
    have hcb := hcert B hB
    have hd := arc_interiors_eq_or_disjoint_of_frontier_vertices hca.2.1 hcb.2.1
      hca.2.2.1 hcb.2.2.1 hca.2.2.2.2.2.1 hcb.2.2.2.2.2.1 hca.2.2.2.2.1 hcb.2.2.2.2.1
    have hcarr := closed_arcs_eq_or_inter_subset_vertices hca.2.1 hcb.2.1
      hca.2.2.1 hcb.2.2.1 hca.2.2.2.2.2.1 hcb.2.2.2.2.2.1 hca.2.2.2.2.1 hcb.2.2.2.2.1
      hca.2.2.2.1 hcb.2.2.2.1
    have hdis : Disjoint (interior A) (interior B) := by
      rcases hd with heq | hh
      · exact (hne (hca.2.2.2.1.symm.trans ((congrArg closure heq).trans hcb.2.2.2.1))).elim
      · exact hh
    exact ⟨hdis,hcarr.resolve_left hne⟩
  · exact Finset.subset_union_left
end MCWDClassification