module
public import MCWDClassification.BothCellTargetCompleteFrontierCharts
public import MCWDClassification.TwoSegmentGermMetricCharts
public import MCWDClassification.PolygonalArcInteriorMetricCharts
public import MCWDClassification.GlobalAxisGermFrontierTransport
public import MCWDClassification.AhlforsPolygonalBoundaryMetricCharts
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- EVERY actual frontier point of BOTH original q-target cells has a
DERIVED GLOBAL chart with BOTH quantitative Lipschitz bounds and exact
local frontier-axis germ. Original cut corners and true endpoints are
included. The SAME cells' compact Jordan boundary families are retained;
no metric chart or global polygonal replacement is a premise. -/
theorem both_target_cells_global_bilipschitz_frontier_germs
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
        ∀ z ∈ frontier Δ,∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ),e z = 0 ∧
          LipschitzWith K e ∧ LipschitzWith K' e.symm ∧
          ∀ᶠ w in 𝓝 z,w ∈ frontier Δ ↔ (e w).im = 0 := by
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
      (∃ (k k' : NNReal) (e : ℂ ≃ₜ ℂ),e z = 0 ∧ LipschitzWith k e ∧ LipschitzWith k' e.symm ∧
        ∀ᶠ w in 𝓝 z,w ∈ frontier (connectedComponentIn (Ω \ K) l) ↔ (e w).im = 0) ∧
      (∃ (k k' : NNReal) (e : ℂ ≃ₜ ℂ),e z = 0 ∧ LipschitzWith k e ∧ LipschitzWith k' e.symm ∧
        ∀ᶠ w in 𝓝 z,w ∈ frontier (connectedComponentIn (Ω \ K) u) ↔ (e w).im = 0) := by
    obtain ⟨a,b,c,hza,hzb,hzc,hab,hac,hbc,hsa,hsb,hsc,hFg,hKg⟩ :=
      finite_polygonal_target_cut_endpoint_three_segment_germs hΩ s hJ hdis hfront hPoly A p q
        hpoly harc hinterior hends hpair z hz
    have hex : z ∉ interior (closure Ω) := by rw [hreg];exact (hΩ.frontier_eq ▸ hEF hz).2
    obtain ⟨⟨aL,bL,hzLa,hzLb,hmeetL,hgL⟩,⟨aR,bR,hzRa,hzRb,hmeetR,hgR⟩⟩ :=
      three_segment_two_cell_frontier_germs hΩ hK hKΩ z a b c hza hzb hzc hab hac hbc
        hsa hsb hsc hFg hKg l u hne (hboth (hEK hz)).1 (hboth (hEK hz)).2 hex
    constructor
    · obtain ⟨k,k',e,V,he0,hL,hLi,hV,hzV,hea⟩ := complex_two_segment_germ_bilipschitz_im_axis z aL bL hzLa hzLb hmeetL hgL
      refine ⟨k,k',e,he0,hL,hLi,?_⟩
      filter_upwards [hV.mem_nhds hzV] with w hw
      exact hea w hw
    · obtain ⟨k,k',e,V,he0,hL,hLi,hV,hzV,hea⟩ := complex_two_segment_germ_bilipschitz_im_axis z aR bR hzRa hzRb hmeetR hgR
      refine ⟨k,k',e,he0,hL,hLi,?_⟩
      filter_upwards [hV.mem_nhds hzV] with w hw
      exact hea w hw
  intro x hx
  dsimp only
  let Δ := connectedComponentIn (Ω \ K) x
  obtain ⟨hΔ,hΔc,hΔk,_haxes,b,hb,hbJ,hbd⟩ :=
    both_target_cells_complete_frontier_charts_and_jordan_families hΩ hΩc hΩk s hJ hdis hfront hPoly
      A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces x hx
  have hxF : x ∈ Ω \ K := by
    rcases mem_insert_iff.mp hx with h | h
    · exact h.symm ▸ hl
    · exact (mem_singleton_iff.mp h).symm ▸ hu
  have hF : IsOpen (Ω \ K) := hΩ.sdiff hK
  refine ⟨hΔ,hΔc,hΔk,b,hb,hbJ,hbd,?_⟩
  intro z hz
  by_cases hzE : z ∈ E
  · rcases mem_insert_iff.mp hx with h | h
    · subst x
      exact (hendpoint z hzE).1
    · have he : x = u := mem_singleton_iff.mp h
      subst x
      exact (hendpoint z hzE).2
  · by_cases hzK : z ∈ K
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hzK
      have hzends : z ∉ ({p i,q i} : Set ℂ) := fun h => hzE (mem_iUnion.mpr ⟨i,h⟩)
      have hzΩ : z ∈ Ω := hinterior i ⟨hzi,hzends⟩
      obtain ⟨k,k',e,V,he0,hL,hLi,hV,hzV,hea⟩ := polygonal_complex_arc_interior_bilipschitz_im_axis (hpoly i) (harc i) ⟨hzi,hzends⟩
      have hgK : ∀ᶠ w in 𝓝 z,w ∈ K ↔ (e w).im = 0 := by
        let O := ⋃ j ∈ Finset.univ.erase i,A j
        have hO : IsClosed O := isClosed_biUnion_finset (fun j _ => hAc j)
        have hzO : z ∉ O := by
          intro hzO
          obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hzO
          exact disjoint_left.mp (hpair (Finset.mem_erase.mp hj).1.symm) hzi hzj
        filter_upwards [hO.isOpen_compl.mem_nhds hzO,hV.mem_nhds hzV] with w hwO hwV
        have hh : w ∈ K ↔ w ∈ A i := by
          constructor
          · intro hwK
            obtain ⟨j,hwj⟩ := mem_iUnion.mp hwK
            by_cases hji : j = i
            · exact hji ▸ hwj
            · exact False.elim (hwO (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hwj⟩))
          · intro hwi
            exact mem_iUnion.mpr ⟨i,hwi⟩
        exact hh.trans (hea w hwV)
      have hgC := global_im_axis_germ_frontier_complement e he0 hgK
      have hgF : ∀ᶠ w in 𝓝 z,w ∈ frontier (Ω \ K) ↔ (e w).im = 0 := by
        filter_upwards [hgC,hΩ.mem_nhds hzΩ] with w hw hwΩ
        have heqset : Kᶜ ∩ Ω = Ω \ K := by ext v;simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff,and_comm]
        have hh := Set.ext_iff.mp (frontier_inter_open_inter (s := Kᶜ) hΩ) w
        rw [heqset] at hh
        have hequiv : w ∈ frontier (Ω \ K) ↔ w ∈ frontier Kᶜ := by
          simpa only [mem_inter_iff,hwΩ,and_true] using hh
        exact hequiv.trans hw
      exact ⟨k,k',e,he0,hL,hLi,global_im_axis_germ_frontier_connectedComponentIn hF x hz e he0 hgF⟩
    · have hzF : z ∈ frontier (Ω \ K) := by
        have heq := connectedComponentIn_open_eq_compl_frontier hF hxF
        change z ∈ frontier (connectedComponentIn (Ω \ K) x) at hz
        rw [heq] at hz
        exact frontier_component_compl_subset isClosed_frontier x hz
      have hzΩF : z ∈ frontier Ω := by
        rcases frontier_inter_subset Ω Kᶜ hzF with ⟨h,_⟩ | ⟨_,h⟩
        · exact h
        · rw [frontier_compl] at h
          exact False.elim (hzK (hK.closure_eq ▸ frontier_subset_closure h))
      obtain ⟨k,k',e,V,he0,hL,hLi,hV,hzV,hea,_hside⟩ := finite_jordan_polygon_boundary_one_sided_bilipschitz_chart
        hΩ hΩc s hJ hdis hfront hPoly hzΩF
      have hgF : ∀ᶠ w in 𝓝 z,w ∈ frontier (Ω \ K) ↔ (e w).im = 0 := by
        filter_upwards [hV.mem_nhds hzV,hK.isOpen_compl.mem_nhds hzK] with w hwV hwK
        have heqset : Ω ∩ Kᶜ = Ω \ K := by ext v;rfl
        have hh := Set.ext_iff.mp (frontier_inter_open_inter (s := Ω) hK.isOpen_compl) w
        rw [heqset] at hh
        have hequiv : w ∈ frontier (Ω \ K) ↔ w ∈ frontier Ω := by
          simpa only [mem_inter_iff,hwK,and_true] using hh
        exact hequiv.trans (hea w hwV)
      exact ⟨k,k',e,he0,hL,hLi,global_im_axis_germ_frontier_connectedComponentIn hF x hz e he0 hgF⟩
end MCWDClassification
