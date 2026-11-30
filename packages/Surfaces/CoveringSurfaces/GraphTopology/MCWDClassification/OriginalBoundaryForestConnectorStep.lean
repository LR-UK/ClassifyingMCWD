module
public import MCWDClassification.ClosedObstacleJordanCrosscutSelection
public import MCWDClassification.PolygonalPlaneUntouchedBoundaryNonseparation
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- CONSTRUCT the next actual connector of the target cut forest and
DERIVE every induction invariant on the SAME original domain. The new
boundary is untouched; the root boundary has finitely many old endpoint
hits. No accessible endpoint, new carrier, nonseparation or cut-system
conclusion is an input. All original names and previous closed cuts stay. -/
theorem exists_next_original_boundary_forest_connector
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (J : PolygonalCircle) (hCJ : J.carrier ∈ s)
    {D : Set Plane} (hD : D ∈ s) (hCD : J.carrier ≠ D)
    (O : Set Plane) (hO : IsClosed O) (hOC : Disjoint O J.carrier)
    (hWc : IsConnected (Ω \ O)) (hDO : (D ∩ O).Finite) :
    ∃ p ∈ J.carrier,∃ q ∈ D,p ≠ q ∧ ∃ P : Set Plane,IsPolygonal P ∧
      IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω \ O ∧
      P ∩ frontier Ω = {p,q} ∧ Disjoint P O ∧
      J.carrier ∩ P = {p} ∧ D ∩ P = {q} ∧ P ⊆ closure Ω ∧
      IsClosed (O ∪ P) ∧ IsConnected (Ω \ (O ∪ P)) ∧ (D ∩ (O ∪ P)).Finite ∧
      (∀ E ∈ s,E ≠ J.carrier → E ≠ D → Disjoint O E → Disjoint (O ∪ P) E) ∧
      ∃ (ws : List Plane) (hws : ws ≠ []),P = poly ws ∧
        ws.head hws = p ∧ ws.getLast hws = q ∧
        ∃ m : ℕ,∃ B : PreArc m,B.carrier = P ∧ B.vertex 0 = p ∧ B.vertex (m+1) = q := by
  have hCO : (J.carrier ∩ O).Finite := by
    rw [disjoint_iff_inter_eq_empty.mp hOC.symm]
    exact finite_empty
  obtain ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,hCP,hDP,hother,hclosure,
    ws,hws,hPws,hhead,hlast,m,B,hBcar,hB0,hB1⟩ :=
    exists_polygonal_crosscut_between_original_frontiers_off_obstacle hΩ hΩk s hJ hdis hfront
      O hO hWc hCJ hD hCD hCO hDO
  have hBin : B.carrier \ {B.vertex 0,B.vertex (m+1)} ⊆ Ω \ O := by
    simpa only [hBcar,hB0,hB1] using hinside
  have hBmeet : J.carrier ∩ B.carrier = {B.vertex 0} := by
    rw [hBcar,hB0]
    exact hCP
  have hBfirst : B.vertex 0 ∈ J.carrier := hB0.symm ▸ hp
  have hBlast : B.vertex (m+1) ∈ frontier Ω := by
    rw [hB1,hfront]
    exact mem_iUnion₂.mpr ⟨D,hD,hq⟩
  have hc := polygonal_untouched_boundary_crosscut_nonseparating_plane hΩ hΩc s hJ hdis hfront
    J B hCJ hBfirst hBmeet hBlast O hO hOC hWc hBin
  rw [hBcar] at hc
  have hset : (Ω \ O) \ P = Ω \ (O ∪ P) := by
    ext z
    simp only [Set.mem_sdiff,mem_union,not_or,and_assoc]
  have hcNew : IsConnected (Ω \ (O ∪ P)) := hset ▸ hc
  have hfinite : (D ∩ (O ∪ P)).Finite := by
    rw [inter_union_distrib_left,hDP]
    exact hDO.union (finite_singleton q)
  have huntouched : ∀ E ∈ s,E ≠ J.carrier → E ≠ D → Disjoint O E → Disjoint (O ∪ P) E := by
    intro E hE hEC hED hOE
    rw [disjoint_left]
    intro z hz hzE
    rcases hz with hzO | hzP
    · exact disjoint_left.mp hOE hzO hzE
    · exact disjoint_left.mp (hother E hE hEC hED) hzE hzP
  exact ⟨p,hp,q,hq,hpq,P,hpoly,harc,hinside,hmeet,hPO,hCP,hDP,hclosure,
    hO.union harc.isArc.isClosed,hcNew,hfinite,huntouched,
    ws,hws,hPws,hhead,hlast,m,B,hBcar,hB0,hB1⟩

end MCWDClassification

