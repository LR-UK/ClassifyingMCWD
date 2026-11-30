module
public import MCWDClassification.TargetCutCellFrontierOffEndpoints
public import MCWDClassification.FinitePolygonalCutEndpointGerms
public import MCWDClassification.ThreeSegmentTwoCellAxisCharts
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
public import MCWDClassification.ComplexCompactRealChartJordanFamily
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- The SAME two cells of the actual finite proper polygonal q-target
have full frontier charts, compact closure, and finite disjoint Jordan
boundary families. True cut endpoints are handled by DERIVED three-region
occupation, not discarded. No cell chart/Jordan/manifold conclusion is
assumed; simple connectivity is not used to infer boundary regularity.
Polygonal boundary certificates are a separate further conclusion. -/
theorem both_target_cells_complete_frontier_charts_and_jordan_families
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
      (∀ z ∈ frontier Δ,∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
        ∀ w ∈ e.source,w ∈ frontier Δ ↔ (e w).re = 0) ∧
      ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier Δ ∧
        (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
        ∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let K := ⋃ i,A i
  let E := ⋃ i,({p i,q i} : Set ℂ)
  have hAc (i : ι) : IsClosed (A i) := by
    have him : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←him]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hAc
  have hKΩ : K ⊆ closure Ω := iUnion_subset hAΩ
  have hEK : E ⊆ K := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    have hzH : H z ∈ H '' A i := by
      rcases mem_insert_iff.mp hzi with h | h
      · rw [h];exact (harc i).left_mem
      · rw [mem_singleton_iff.mp h];exact (harc i).right_mem
    obtain ⟨v,hv,hvz⟩ := hzH
    exact H.injective hvz ▸ hv
  have hEF : E ⊆ frontier Ω := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
    rcases mem_insert_iff.mp hzi with h | h
    · exact h.symm ▸ (hends i).1
    · exact (mem_singleton_iff.mp h).symm ▸ (hends i).2
  have hboth : K ⊆ frontier (connectedComponentIn (Ω \ K) l) ∩ frontier (connectedComponentIn (Ω \ K) u) :=
    iUnion_subset htraces
  have hreg := interior_closure_eq_of_finite_jordan_frontier hΩ hΩc s hJ hdis hfront
  have hendpoint (z : ℂ) (hz : z ∈ E) :
      (∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
        ∀ w ∈ e.source,w ∈ frontier (connectedComponentIn (Ω \ K) l) ↔ (e w).re = 0) ∧
      (∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
        ∀ w ∈ e.source,w ∈ frontier (connectedComponentIn (Ω \ K) u) ↔ (e w).re = 0) := by
    obtain ⟨a,b,c,hza,hzb,hzc,hab,hac,hbc,hsa,hsb,hsc,hFg,hKg⟩ :=
      finite_polygonal_target_cut_endpoint_three_segment_germs hΩ s hJ hdis hfront hPoly A p q
        hpoly harc hinterior hends hpair z hz
    have hex : z ∉ interior (closure Ω) := by
      rw [hreg]
      exact (hΩ.frontier_eq ▸ hEF hz).2
    exact three_segment_two_cell_frontier_axis_charts hΩ hK hKΩ z a b c hza hzb hzc hab hac hbc
      hsa hsb hsc hFg hKg l u hne (hboth (hEK hz)).1 (hboth (hEK hz)).2 hex
  have hoff := (target_cut_cell_frontier_axis_off_finite_endpoints hΩ s hJ hdis hfront A p q hpoly harc hinterior hpair).2
  intro x hx
  dsimp only
  let Δ := connectedComponentIn (Ω \ K) x
  have hxF : x ∈ Ω \ K := by
    rcases mem_insert_iff.mp hx with h | h
    · exact h.symm ▸ hl
    · exact (mem_singleton_iff.mp h).symm ▸ hu
  have hΔ : IsOpen Δ := (hΩ.sdiff hK).connectedComponentIn
  have hΔc : IsConnected Δ := isConnected_connectedComponentIn_iff.mpr hxF
  have hΔsub : Δ ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔk : IsCompact (closure Δ) := hΩk.of_isClosed_subset isClosed_closure (closure_mono hΔsub)
  have haxis : ∀ z ∈ frontier Δ,∃ e : OpenPartialHomeomorph ℂ ℂ,z ∈ e.source ∧ e z = 0 ∧
      ∀ w ∈ e.source,w ∈ frontier Δ ↔ (e w).re = 0 := by
    intro z hz
    by_cases hzE : z ∈ E
    · rcases mem_insert_iff.mp hx with h | h
      · subst x
        exact (hendpoint z hzE).1
      · have he : x = u := mem_singleton_iff.mp h
        subst x
        exact (hendpoint z hzE).2
    · exact hoff x z hz hzE
  have hreal : ∀ z : frontier Δ,∃ e : OpenPartialHomeomorph (frontier Δ) ℝ,z ∈ e.source := by
    intro z
    obtain ⟨e,hze,_he0,hea⟩ := haxis z z.property
    exact real_chart_on_subtype_of_axis_coordinate e (frontier Δ) z hze hea
  obtain ⟨b,hb,hbJ,hbd⟩ := exists_complex_disjoint_jordan_family_of_compact_real_charts (frontier Δ)
    (hΔk.of_isClosed_subset isClosed_frontier frontier_subset_closure) hreal
  exact ⟨hΔ,hΔc,hΔk,haxis,b,hb,hbJ,hbd⟩
end MCWDClassification
