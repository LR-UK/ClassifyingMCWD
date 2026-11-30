module
public import MCWDClassification.DistinctJordanBoundaryCrosscut
public import MCWDClassification.PolygonalArcInteriorVertexGerms

@[expose] public section
noncomputable section
open Set Function Schoenflies Filter
open scoped Topology
namespace MCWDClassification

/-- Retain the SAME constructed distinct-frontier polygonal connector,
its original raw vertex list and true endpoints, and derive an injective
ordered SAME-carrier realization with every actual interior corner germ.
No target corner/germ/atlas is an input. Critical avoidance/full q-system
remain separate selection obligations. -/
theorem exists_polygonal_crosscut_with_realized_interior_vertex_germs
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {C D : Set Plane} (hC : C ∈ s) (hD : D ∈ s) (hCD : C ≠ D) :
    ∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
      P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q ∧
        ∃ m : ℕ,∃ B : Schoenflies.PreArc m,B.carrier = P ∧ B.vertex 0 = p ∧ B.vertex (m+1) = q ∧
          ∀ i,i < m → B.vertex (i+1) ≠ B.vertex i ∧ B.vertex (i+1) ≠ B.vertex (i+2) ∧
            segment ℝ (B.vertex (i+1)) (B.vertex i) ∩
              segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) = {B.vertex (i+1)} ∧
            ∀ᶠ x in 𝓝 (B.vertex (i+1)),x ∈ P ↔
              x ∈ segment ℝ (B.vertex (i+1)) (B.vertex i) ∪
                segment ℝ (B.vertex (i+1)) (B.vertex (i+2)) := by
  obtain ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hclosure,ws,hws,hPws,hhead,hlast⟩ :=
    exists_polygonal_crosscut_between_distinct_jordan_frontiers hΩ hΩc hΩk s hJ hdis hfront hC hD hCD
  obtain ⟨m,B,hcarrier,h0,h1,hgerms⟩ := exists_preArc_with_interior_corner_germs harc hpoly
  exact ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hclosure,ws,hws,hPws,hhead,hlast,
    m,B,hcarrier,h0,h1,hgerms⟩

end MCWDClassification
