module
public import MCWDClassification.DistinctJordanCrosscutVertexData
@[expose] public section
noncomputable section
open Set Function Schoenflies Filter
open scoped Topology
namespace MCWDClassification

/-- Exact component-range form of the existing polygonal collar theorem.
It constructs genuine two-sided collars and two covering components from
ordinary target geometry. The two components MAY coincide; no separation,
nonseparation, hole-merging or global q-cut conclusion is assumed. -/
theorem polygonal_crosscut_component_range_subset_pair
    {Ω P : Set Plane} {p q : Plane} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (harc : IsArcBetween P p q) (hpoly : IsPolygonal P)
    (hp : p ∉ Ω) (hq : q ∉ Ω) (hinside : P \ {p,q} ⊆ Ω) :
    HasArcCollars Ω P ∧ ∃ l ∈ Ω \ P,∃ r ∈ Ω \ P,
      connectedComponentIn (Ω \ P) '' (Ω \ P) ⊆
        {connectedComponentIn (Ω \ P) l,connectedComponentIn (Ω \ P) r} := by
  have hcollars := hasArcCollars_of_isPolygonal hΩ hp hq hinside harc hpoly
  obtain ⟨l,hl,r,hr,hcover⟩ := crosscut_at_most_two hΩ hΩc harc hpoly hp hq hinside hcollars
  refine ⟨hcollars,l,hl,r,hr,?_⟩
  rintro S ⟨x,hx,rfl⟩
  rcases hcover x hx with hL | hR
  · exact mem_insert_iff.mpr (Or.inl (connectedComponentIn_eq hL).symm)
  · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (connectedComponentIn_eq hR).symm))

/-- Retain the SAME actual distinct-frontier connector, its raw list and
realized original vertex/germ data, and derive true collars and an actual
at-most-two component cover. This is a necessary target cutting step,
NOT the still-unproved nonseparation/global q/two-cell selection. -/
theorem exists_distinct_frontier_polygonal_crosscut_with_component_cover
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {C D : Set Plane} (hC : C ∈ s) (hD : D ∈ s) (hCD : C ≠ D) :
    ∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧ P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω ∧
      HasArcCollars Ω P ∧
      (∃ l ∈ Ω \ P,∃ r ∈ Ω \ P,
        connectedComponentIn (Ω \ P) '' (Ω \ P) ⊆
          {connectedComponentIn (Ω \ P) l,connectedComponentIn (Ω \ P) r}) ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q ∧
        ∃ m : ℕ,∃ B : PreArc m,B.carrier = P ∧ B.vertex 0 = p ∧ B.vertex (m+1) = q ∧
          ∀ i,i < m → B.vertex (i+1) ≠ B.vertex i ∧ B.vertex (i+1) ≠ B.vertex (i+2) ∧
            segment ℝ (B.vertex (i+1)) (B.vertex i) ∩
              segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) = {B.vertex (i+1)} ∧
            ∀ᶠ x in 𝓝 (B.vertex (i+1)),x ∈ P ↔
              x ∈ segment ℝ (B.vertex (i+1)) (B.vertex i) ∪
                segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) := by
  obtain ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hclosure,ws,hws,hPws,hhead,hlast,
    m,B,hcar,h0,h1,hgerms⟩ := exists_polygonal_crosscut_with_realized_interior_vertex_germs
      hΩ hΩc hΩk s hJ hdis hfront hC hD hCD
  have hpF : p ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨C,hC,hp⟩
  have hqF : q ∈ frontier Ω := hfront.symm ▸ mem_iUnion₂.mpr ⟨D,hD,hq⟩
  have hpnot : p ∉ Ω := (hΩ.frontier_eq ▸ hpF).2
  have hqnot : q ∉ Ω := (hΩ.frontier_eq ▸ hqF).2
  obtain ⟨hcollars,hcover⟩ := polygonal_crosscut_component_range_subset_pair
    hΩ hΩc.isPreconnected harc hpoly hpnot hqnot hinside
  exact ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hclosure,hcollars,hcover,
    ws,hws,hPws,hhead,hlast,m,B,hcar,h0,h1,hgerms⟩

end MCWDClassification
