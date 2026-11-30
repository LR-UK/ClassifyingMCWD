module
public import MCWDClassification.PolygonalArcComplexVertexData
public import MCWDClassification.PolygonalNetworkPreArcPresentation
public import MCWDClassification.AxisComplementFrontierCharts
public import MCWDClassification.AnalyticComponentFrontiers

@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- Original polygonal arc vertices form a DERIVED finite exception set
containing its true endpoints. Every other point of the SAME carrier has
a genuine regular analytic arc chart in the fixed complex coordinates. -/
theorem polygonal_complex_arc_finite_regular_markers
    {A : Set ℂ} {p q : ℂ}
    (hp : IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A))
    (ha : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph p) (EremenkosConjecture.complexPlaneHomeomorph q)) :
    ∃ P : Set ℂ,P.Finite ∧ ({p,q} : Set ℂ) ⊆ P ∧
      ∀ z ∈ A,z ∉ P → FunctionTheory.HasRegularAnalyticArcAt A z := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨m,B,hB,h0,h1⟩ := exists_preArc_of_isArcBetween ha hp
  let P := H.symm '' (B.vertex '' Iic (m+1))
  have hmarkers := preArc_complex_finite_vertex_markers B
  refine ⟨P,hmarkers.1,?_,?_⟩
  · change ({p,q} : Set ℂ) ⊆ H.symm '' (B.vertex '' Iic (m+1))
    simpa only [h0,h1,Homeomorph.symm_apply_apply] using hmarkers.2.1
  · intro z hz hzP
    have hzB : H z ∈ B.carrier := hB.symm ▸ mem_image_of_mem H hz
    have harc := preArc_complex_nonvertex_regular_analytic B hzB hzP
    have hpre : H ⁻¹' B.carrier = A := by rw [hB,preimage_image_eq _ H.injective]
    change FunctionTheory.HasRegularAnalyticArcAt (H ⁻¹' B.carrier) z at harc
    exact hpre ▸ harc

/-- Regular analytic boundary and cut germs pass to the ACTUAL component
frontier. The removed cut is required to lie in the open domain away from
the displayed exceptional points; no component chart is supplied. -/
theorem open_sdiff_component_frontier_regular_analytic
    {Ω K P : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K)
    (hΩarc : ∀ z ∈ frontier Ω,z ∉ P → FunctionTheory.HasRegularAnalyticArcAt (frontier Ω) z)
    (hKarc : ∀ z ∈ K,z ∉ P → z ∈ Ω ∧ FunctionTheory.HasRegularAnalyticArcAt K z)
    (a : ℂ) {z : ℂ} (hz : z ∈ frontier (connectedComponentIn (Ω \ K) a)) (hzP : z ∉ P) :
    FunctionTheory.HasRegularAnalyticArcAt (frontier (connectedComponentIn (Ω \ K) a)) z := by
  let F := Ω \ K
  have hF : IsOpen F := hΩ.sdiff hK
  have hnon : (connectedComponentIn F a).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have hz' : z ∈ frontier (connectedComponentIn F a) := hz
    simp only [he,frontier_empty,mem_empty_iff_false] at hz'
  have ha : a ∈ F := connectedComponentIn_nonempty_iff.mp hnon
  have hzF : z ∈ frontier F := by
    have heq := connectedComponentIn_open_eq_compl_frontier hF ha
    have hz' : z ∈ frontier (connectedComponentIn F a) := hz
    rw [heq] at hz'
    exact frontier_component_compl_subset isClosed_frontier a hz'
  have hright : F = Ω ∩ Kᶜ := by ext w; rfl
  have hleft : F = Kᶜ ∩ Ω := by ext w; exact and_comm
  have harcF : FunctionTheory.HasRegularAnalyticArcAt (frontier F) z := by
    by_cases hzK : z ∈ K
    · obtain ⟨hzΩ,e,hze,he,hei,he0,hea⟩ := hKarc z hzK hzP
      have hcomplement : FunctionTheory.HasRegularAnalyticArcAt (frontier Kᶜ) z :=
        ⟨e,hze,he,hei,he0,axis_coordinate_frontier_complement e hea⟩
      simpa only [hleft] using hasRegularAnalyticArcAt_frontier_inter_open hΩ hzΩ hcomplement
    · have hzΩ : z ∈ frontier Ω := by
        have hzI : z ∈ frontier (Ω ∩ Kᶜ) := by simpa only [hright] using hzF
        rcases frontier_inter_subset Ω Kᶜ hzI with ⟨h,_⟩ | ⟨_,h⟩
        · exact h
        · rw [frontier_compl] at h
          exact (hzK (hK.closure_eq ▸ frontier_subset_closure h)).elim
      simpa only [hright] using hasRegularAnalyticArcAt_frontier_inter_open
        hK.isOpen_compl hzK (hΩarc z hzΩ hzP)
  exact hasRegularAnalyticArcAt_frontier_connectedComponentIn hF a hz harcF

/-- ONE derived finite original corner set works for EVERY actual cell
of the original polygonal cut complement. The regular analytic frontier
germs, including the corner-removed carriers needed by Sard, are outputs;
no PolygonalCircle certificate for the cell is assumed. -/
theorem polygonal_network_cells_finite_analytic_frontiers
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A)) :
    ∃ P : Set ℂ,P.Finite ∧ (∀ i,({p i,q i} : Set ℂ) ⊆ P) ∧
      ∀ a z : ℂ,z ∈ frontier (connectedComponentIn (Ω \ ⋃ i,A i) a) → z ∉ P →
        FunctionTheory.HasRegularAnalyticArcAt (frontier (connectedComponentIn (Ω \ ⋃ i,A i) a)) z ∧
        FunctionTheory.HasRegularAnalyticArcAt (frontier (connectedComponentIn (Ω \ ⋃ i,A i) a) \ P) z := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨P0,hP0,hbase⟩ := exists_finite_polygonal_family_corner_set s hJ hdis hPoly
  have hcut (i : ι) := polygonal_complex_arc_finite_regular_markers (hpoly i) (harc i)
  choose Q hQ hends hregular using hcut
  let P := P0 ∪ ⋃ i,Q i
  have hP : P.Finite := hP0.union (Set.finite_iUnion hQ)
  let K := ⋃ i,A i
  have hAc (i : ι) : IsClosed (A i) := by
    have he : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←he]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hAc
  have hΩarc : ∀ z ∈ frontier Ω,z ∉ P → FunctionTheory.HasRegularAnalyticArcAt (frontier Ω) z := by
    intro z hz hzP
    have h := hbase z (hfront ▸ hz) (fun h => hzP (Or.inl h))
    simpa only [←hfront] using h
  have hKarc : ∀ z ∈ K,z ∉ P → z ∈ Ω ∧ FunctionTheory.HasRegularAnalyticArcAt K z := by
    intro z hz hzP
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
    have hzQi : z ∉ Q i := fun h => hzP (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have hzends : z ∉ ({p i,q i} : Set ℂ) := fun h => hzQi (hends i h)
    refine ⟨hinterior i ⟨hzi,hzends⟩,?_⟩
    let O := ⋃ j ∈ Finset.univ.erase i,A j
    have hOc : IsClosed O := isClosed_biUnion_finset (fun j _ => hAc j)
    have hzO : z ∉ O := by
      intro h
      obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (hpair (Finset.ne_of_mem_erase hj)) hzj hzi
    apply hasRegularAnalyticArcAt_congr_nhds (hregular i z hzi hzQi)
    filter_upwards [hOc.isOpen_compl.mem_nhds hzO] with w hw
    constructor
    · intro hwi
      exact mem_iUnion.mpr ⟨i,hwi⟩
    · intro hwK
      obtain ⟨j,hwj⟩ := mem_iUnion.mp hwK
      by_cases hji : j = i
      · exact hji ▸ hwj
      · exact (hw (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,hwj⟩)).elim
  refine ⟨P,hP,?_,?_⟩
  · intro i z hz
    exact Or.inr (mem_iUnion.mpr ⟨i,hends i hz⟩)
  · intro a z hz hzP
    have hfull := open_sdiff_component_frontier_regular_analytic hΩ hK hΩarc hKarc a hz hzP
    refine ⟨hfull,?_⟩
    apply hasRegularAnalyticArcAt_congr_nhds hfull
    filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hzP] with w hw
    change (w ∈ frontier (connectedComponentIn (Ω \ K) a)) ↔
      (w ∈ frontier (connectedComponentIn (Ω \ K) a) ∧ w ∉ P)
    exact (and_iff_left hw).symm

end MCWDClassification
