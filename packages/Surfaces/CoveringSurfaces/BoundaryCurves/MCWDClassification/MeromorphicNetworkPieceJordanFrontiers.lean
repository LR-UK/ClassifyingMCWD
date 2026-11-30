module
public import MCWDClassification.NetworkPieceCellComponentIdentity
public import MCWDClassification.MeromorphicNetworkCellCriticalRadii
public import MCWDClassification.MeromorphicAnalyticCellRadialJordanFrontiers
public import MCWDClassification.BothCellTargetCompleteFrontierCharts

@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ONE derived null exceptional-radius set makes EVERY actual source
piece of the SAME original two-cell cut network have complete frontier
charts and a finite disjoint Jordan boundary family. The radius and original
marked source component are unchanged. The cell preimage identity, finite
corner exclusions, actual Sard data and both target cells' Jordan geometry
are derived from the original network; none is an added source-chart or
source-Jordan premise. -/
theorem forwardComponent_network_pieces_good_radii_jordan_frontiers
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (hCells : connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
      {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) u}) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R : ℝ,0 < R → R ∉ N → ∀ a : ℂ,
        let U := (f.forwardComponent z n : Set ℂ)
        let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
        ∀ x ∈ C \ K,
          let D := connectedComponentIn (C \ K) x
          IsCompact (frontier D) ∧
            (∀ v ∈ frontier D,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
              ∀ w ∈ e.source,w ∈ frontier D ↔ (e w).re = 0) ∧
            (∀ v : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,v ∈ e.source) ∧
            ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier D ∧
              (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
              (∀ C ∈ b,∀ D' ∈ b,C ≠ D' → Disjoint C D') := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let U := (f.forwardComponent z n : Set ℂ)
  let Kt := ⋃ i,A i
  let Δ := fun c : ℂ => connectedComponentIn (Ω \ Kt) c
  have hAc (i : ι) : IsClosed (A i) := by
    have he : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←he]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hKt : IsClosed Kt := isClosed_iUnion_of_finite hAc
  have hΔΩ (c : ℂ) : Δ c ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔV (c : ℂ) : closure (Δ c) ⊆ f.forwardComponent z (n+1) :=
    (closure_mono (hΔΩ c)).trans hΩV
  have hΔavoid (c : ℂ) : Disjoint (frontier (Δ c))
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)) := by
    apply disjoint_left.mpr
    intro y hy hcrit
    rcases MCWDClassification.cut_cell_frontier_subset_original_network hΩ hKt c hy with h | h
    · exact disjoint_left.mp havoidBoundary h hcrit
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (havoid i) hi hcrit
  obtain ⟨P,hP,hCritical⟩ := f.forwardComponent_network_cell_null_critical_radii z n
    hΩ s hJ hdis hfront hPoly havoidBoundary A p q hpoly harc hinterior hpair havoid
  obtain ⟨Nl,hNl,h0l,hSardl⟩ := hCritical l
  obtain ⟨Nr,hNr,h0r,hSardr⟩ := hCritical u
  have hgeometry := MCWDClassification.both_target_cells_complete_frontier_charts_and_jordan_families
    hΩ hΩc hΩk s hJ hdis hfront hPoly A p q hAΩ hpoly harc hinterior hends hpair
      l u hl hu hne htraces
  obtain ⟨hlO,hlC,hlK,_hlAxes,bl,hbl,hblJ,hblDis⟩ := hgeometry l (by simp)
  obtain ⟨hrO,hrC,hrK,_hrAxes,br,hbr,hbrJ,hbrDis⟩ := hgeometry u (by simp)
  obtain ⟨Ml,hMl,hMl0,hMlData⟩ := f.forwardComponent_analytic_cell_good_radii_jordan_frontiers
    hn hz n hlO hlC hlK (hΔV l) bl hblJ hblDis hbl.symm (hΔavoid l) P hP Nl hNl h0l hSardl
  obtain ⟨Mr,hMr,hMr0,hMrData⟩ := f.forwardComponent_analytic_cell_good_radii_jordan_frontiers
    hn hz n hrO hrC hrK (hΔV u) br hbrJ hbrDis hbr.symm (hΔavoid u) P hP Nr hNr h0r hSardr
  refine ⟨Ml ∪ Mr,measure_union_null hMl hMr,Or.inl hMl0,?_⟩
  intro R hR hRN a
  dsimp only
  intro x hx
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' Kt
  have hfx : f.representative x ∈ Ω \ Kt := by
    have hxC : x ∈ C := hx.1
    exact ⟨(connectedComponentIn_subset _ _ hxC).1.2,
      fun h => hx.2 ⟨subset_closure hxC,h⟩⟩
  have htarget : connectedComponentIn (Ω \ Kt) '' (Ω \ Kt) = ({Δ l,Δ u} : Set (Set ℂ)) := hCells
  have hlabel := htarget ▸ mem_image_of_mem (connectedComponentIn (Ω \ Kt)) hfx
  change Δ (f.representative x) ∈ ({Δ l,Δ u} : Set (Set ℂ)) at hlabel
  have hId := f.forwardComponent_radial_network_piece_eq_cell_radial_component hn hz n Ω hΩk hΩV a R Kt x hx
  change connectedComponentIn (C \ K) x =
    connectedComponentIn ((U ∩ f.representative ⁻¹' Δ (f.representative x)) ∩ ball (0 : ℂ) R) x at hId
  rcases mem_insert_iff.mp hlabel with heq | heq
  · rw [heq] at hId
    have hdata := hMlData R hR (fun h => hRN (Or.inl h)) x
    dsimp only [C,K,U,Kt,Δ] at hId
    rw [hId]
    exact hdata
  · have heq' : Δ (f.representative x) = Δ u := mem_singleton_iff.mp heq
    rw [heq'] at hId
    have hdata := hMrData R hR (fun h => hRN (Or.inr h)) x
    dsimp only [C,K,U,Kt,Δ] at hId
    rw [hId]
    exact hdata

end WanderingDynamics.PlaneMeromorphicMap
