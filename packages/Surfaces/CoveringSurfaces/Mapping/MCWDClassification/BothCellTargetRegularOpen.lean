module
public import MCWDClassification.BothCellTargetCompleteFrontierCharts
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- Regular openness of EVERY actual cell of the SAME two-cell polygonal
network follows from its derived finite Jordan boundary, not from simple
connectivity or an arbitrary slit-network assumption. -/
theorem both_target_cells_regular_open
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (hCells : ∀ y ∈ Ω \ ⋃ i,A i,
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) l ∨
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) u) :
    ∀ y ∈ Ω \ ⋃ i,A i,
      interior (closure (connectedComponentIn (Ω \ ⋃ i,A i) y)) =
        connectedComponentIn (Ω \ ⋃ i,A i) y := by
  have hbase := both_target_cells_complete_frontier_charts_and_jordan_families hΩ hΩc hΩk
    s hJ hdis hfront hPoly A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces
  have hreg (v : ℂ) (hv : v ∈ ({l,u} : Set ℂ)) :
      interior (closure (connectedComponentIn (Ω \ ⋃ i,A i) v)) =
        connectedComponentIn (Ω \ ⋃ i,A i) v := by
    obtain ⟨ho,hc,_hk,_hchart,b,hb,hbJ,hbd⟩ := hbase v hv
    exact interior_closure_eq_of_finite_jordan_frontier ho hc b hbJ hbd hb.symm
  intro y hy
  rcases hCells y hy with he | he
  · rw [he]
    exact hreg l (by simp)
  · rw [he]
    exact hreg u (by simp)
end MCWDClassification
