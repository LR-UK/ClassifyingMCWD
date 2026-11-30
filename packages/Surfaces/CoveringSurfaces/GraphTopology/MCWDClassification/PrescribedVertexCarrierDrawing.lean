module
public import MCWDClassification.CompactRealChartUnitEndpointSubdivision
public import MCWDClassification.ExplicitOpenArcPrimalDrawing

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification

/-- CONSTRUCT the actual finite curved drawing of a compact real-charted
carrier with EVERY prescribed point retained as a vertex. No finite arcs,
drawing or polygonal replacement is supplied as a hypothesis. -/
theorem exists_named_carrier_drawing_containing_prescribed_vertices
    (K : Set Plane) (hK : IsCompact K)
    (hcharts : ∀ x : K,∃ e : OpenPartialHomeomorph K ℝ,x ∈ e.source)
    (W : Finset K) :
    ∃ (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),G.Finite ∧ G.IsDrawing d ∧
      Graph.pointSet G d = K ∧ (∀ x ∈ W,(x : Plane) ∈ V(G)) ∧ V(G) ⊆ K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨V,F,hcover,hW,hcert,hpair,_⟩ :=
    finite_real_chart_unit_arcs_with_endpoint_only_intersections K hcharts W
  have hunit : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
    intro A hA
    obtain ⟨_,hcl,_,_,hdis,hfr,δ,hc,hi,hclosed,hopen,_,hne,hv0,hv1⟩ := hcert A hA
    have hminus : A \ (V : Set K) = interior A := by
      ext x
      constructor
      · intro hx
        by_contra hn
        have hxF : x ∈ frontier A := ⟨hcl.closure_eq.symm ▸ hx.1,hn⟩
        exact hx.2 (hfr hxF)
      · intro hx
        exact ⟨interior_subset hx,fun hxV => disjoint_left.mp hdis hx hxV⟩
    exact ⟨δ,hc,hi,hclosed,hminus.trans hopen,hne,hv0,hv1⟩
  obtain ⟨G,d,hfin,hdraw,hpoint,hV,_,_,_,_⟩ :=
    exists_named_primal_drawing_of_explicit_unit_arc_subdivision
      (Subtype.val : K → Plane) continuous_subtype_val Subtype.val_injective V F hcover
      hunit (fun A hA B hB hne => (hpair A hA B hB hne).2)
  refine ⟨G,d,hfin,hdraw,?_,?_,?_⟩
  · simpa only [Subtype.range_coe_subtype,Set.ofPred_mem_eq] using hpoint
  · intro x hx
    rw [hV]
    exact ⟨x,hW hx,rfl⟩
  · rw [hV]
    rintro x ⟨p,_,rfl⟩
    exact p.property

end MCWDClassification

