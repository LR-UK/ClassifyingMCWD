module
public import MCWDClassification.BothCellTargetGlobalMetricGerms
public import MCWDClassification.OccupiedMetricGermCharts
public import MCWDClassification.CompactBoundaryMetricAtlas
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- Genuine occupied upper-half-plane metric charts at EVERY frontier
point of the exact original target cells, DERIVED from their actual geometry
and proved finite Jordan boundaries. No metric chart or side premise. -/
theorem both_target_cells_occupied_bilipschitz_boundary_charts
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
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u)) :
    ∀ x ∈ ({l,u} : Set ℂ),
      let Δ := connectedComponentIn (Ω \ ⋃ i,A i) x
      IsOpen Δ ∧ IsConnected Δ ∧ IsCompact (closure Δ) ∧
      ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier Δ ∧
        (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧
        ∀ z ∈ frontier Δ,∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e z = 0 ∧
          LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ z ∈ V ∧
          (∀ w ∈ V,w ∈ frontier Δ ↔ (e w).im = 0) ∧
          ∀ w ∈ V,w ∈ Δ ↔ 0 < (e w).im := by
  intro x hx
  dsimp only
  obtain ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,hpoint⟩ := both_target_cells_global_bilipschitz_frontier_germs
    hΩ hΩc hΩk s hJ hdis hfront hPoly A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces x hx
  refine ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,?_⟩
  intro z hz
  obtain ⟨K,K',e,he0,hL,hLi,hgerm⟩ := hpoint z hz
  obtain ⟨c,V,hc0,hcL,hcLi,hV,hzV,haxis,hside⟩ := finite_jordan_occupied_bilipschitz_chart_of_global_germ
    hΔ hΔc b hbJ hbd hb.symm hz K K' e he0 hL hLi hgerm
  exact ⟨K,K',c,V,hc0,hcL,hcLi,hV,hzV,haxis,hside⟩
/-- The EXACT uniform metric atlas required by the existing Ahlfors
short-crosscut cap proof, DERIVED for EACH SAME original target cell.
The constants, actual chart windows and Lebesgue radius are constructed;
no atlas, Jordan-cell or PolygonalCircle replacement premise is added. -/
theorem both_target_cells_derived_uniform_metric_atlas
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
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u)) :
    ∀ x ∈ ({l,u} : Set ℂ),
      let Δ := connectedComponentIn (Ω \ ⋃ i,A i) x
      IsOpen Δ ∧ IsConnected Δ ∧ IsCompact (closure Δ) ∧
      ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier Δ ∧
        (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
        (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧
        ∃ (T : Finset (frontier Δ)) (K K' : NNReal)
          (e : frontier Δ → ℂ ≃ₜ ℂ) (V : frontier Δ → Set ℂ) (δ : ℝ),
          1 ≤ K ∧ 1 ≤ K' ∧ 0 < δ ∧
          (∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
            IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier Δ ↔ (e i w).im = 0) ∧
            (∀ w ∈ V i,w ∈ Δ ↔ 0 < (e i w).im)) ∧
          ∀ z ∈ frontier Δ,∃ i ∈ T,ball z δ ⊆ V i := by
  intro x hx
  dsimp only
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) x
  obtain ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,hpoint⟩ := both_target_cells_occupied_bilipschitz_boundary_charts
    hΩ hΩc hΩk s hJ hdis hfront hPoly A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces x hx
  have hc : IsCompact (frontier Δ) := hΔk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨T,K,K',e,V,δ,hK,hK',hδ,hcharts,hcover⟩ := compact_frontier_exists_uniform_occupied_metric_atlas hc
    (fun z => hpoint z z.property)
  exact ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,T,K,K',e,V,δ,hK,hK',hδ,hcharts,hcover⟩
end MCWDClassification
