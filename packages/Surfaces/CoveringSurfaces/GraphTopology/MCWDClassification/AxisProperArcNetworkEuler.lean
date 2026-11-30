module
public import MCWDClassification.FiniteDisjointProperArcNetworks
public import MCWDClassification.ComplexCompactRealChartJordanFamily
public import MCWDClassification.ProperCrosscutGlobalFaceCount
public import MCWDClassification.DegreeTwoBoundaryCrosscutDrawing
public import MCWDClassification.ComponentRangeCountTransport
public import MCWDClassification.JordanDomainSphereComponents
public import MCWDClassification.WeakCurvedPlanarEuler
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies unitInterval
open scoped Topology Graph
namespace MCWDClassification
/-- Actual proper-arc network geometry derives its connected source dual
AND source Euler defect. Polygon corners need only actual axis charts.
Finite source pieces, primal drawings and global face counts are constructed;
no finite-dual/Euler/counting conclusion is an input. -/
theorem exists_axis_proper_arc_network_dual_euler
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C)
    (hCk : IsCompact (closure C))
    (hcharts : ∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (hpair : ∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) :
    (connectedComponentIn (C \ K) '' (C \ K)).Finite ∧
    ∃ Q : Graph (Set C) (Set Plane),Q.Finite ∧ Q.Connected ∧
      V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
        ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ∧
      E(Q) = (T : Set (Set Plane)) ∧
      (∀ B S,Q.Inc B S ↔ B ∈ T ∧ S ∈ V(Q) ∧
        (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S) ∧
      E(Q).ncard = T.card ∧
      V(Q).ncard = (connectedComponentIn (C \ K) '' (C \ K)).ncard ∧
      (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((sphereConnectivity C).toNat : ℤ)-2 := by
  classical
  obtain ⟨Q,hQfin,hQconn,hQV,hQE,hQInc⟩ :=
    exists_connected_dual_graph_of_axis_proper_arcs H hC hCc T hcover hcuts haxis
  let : Q.Finite := hQfin
  have hrelative := Graph.finite_vertexSet Q
  rw [hQV] at hrelative
  have hpre : (Subtype.val : C → ℂ) ⁻¹' (C \ K) = ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ := by
    ext p
    exact and_iff_right p.property
  have htrans := image_subtype_component_range (show C \ K ⊆ C from sdiff_subset)
  rw [hpre] at htrans
  have hcomplex : (connectedComponentIn (C \ K) '' (C \ K)).Finite := by
    have hh := hrelative.image (fun R : Set C => (Subtype.val : C → ℂ) '' R)
    rwa [htrans] at hh
  let D := H '' C
  have hD : IsOpen D := H.isOpenMap C hC
  have hDc : IsConnected D := hCc.image H H.continuous.continuousOn
  have hDk : IsCompact (closure D) := by
    rw [← H.image_closure]
    exact hCk.image H.continuous
  have hFD : frontier D = H '' frontier C := (H.image_frontier C).symm
  have hFK : IsCompact (frontier D) := by
    rw [hFD]
    exact (hCk.of_isClosed_subset isClosed_frontier frontier_subset_closure).image H.continuous
  have hchartsD : ∀ x : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,x ∈ e.source := by
    rw [hFD]
    exact real_charts_image_homeomorph H (frontier C) hcharts
  obtain ⟨b,hbcover,hbJ,hbdis⟩ := exists_disjoint_jordan_family_of_compact_real_charts (frontier D) hFK hchartsD
  have hproperD : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ frontier D ∧ q ∈ frontier D ∧ B \ {p,q} ⊆ D := by
    intro B hB
    obtain ⟨p,q,hpq,harc,hp,hq,hint⟩ := hcuts B hB
    exact ⟨p,q,hpq,harc,hFD.symm ▸ hp,hFD.symm ▸ hq,hint⟩
  obtain ⟨G,d,J,e,hGfin,hGdraw,hGpoint,_hGdegree,_hGcard,hJfin,hJdraw,hV,_hE,hJpoint,
      _hJcard,hJdefect,_hold,_hnew,hface⟩ :=
    exists_degree_two_boundary_crosscut_drawing_with_source_faces hD hFK hchartsD T hproperD hpair
  have hCutImage : H '' (C \ K) = D \ ⋃ B ∈ T,B := by
    change H '' (C \ K) = (H '' C) \ ⋃ B ∈ T,B
    rw [image_sdiff H.injective,hcover]
  have hplane : (connectedComponentIn (D \ ⋃ B ∈ T,B) '' (D \ ⋃ B ∈ T,B)).Finite := by
    have hh := hcomplex.image (fun S : Set ℂ => H '' S)
    have heq := H.image_component_range (C \ K)
    rw [hCutImage] at heq
    rwa [heq] at hh
  have hcutcl : (⋃ B ∈ T,B) ⊆ closure D := by
    intro x hx
    obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
    obtain ⟨p,q,_hpq,_harc,hp,hq,hint⟩ := hproperD B hB
    by_cases hxp : x = p
    · exact hxp.symm ▸ frontier_subset_closure hp
    by_cases hxq : x = q
    · exact hxq.symm ▸ frontier_subset_closure hq
    exact subset_closure (hint ⟨hxB,by simpa only [mem_insert_iff,mem_singleton_iff,not_or] using And.intro hxp hxq⟩)
  have hback : H.symm '' D = C := by simp only [D,image_image,H.symm_apply_apply,image_id']
  have hsphere := sphereConnectivity_bounded_jordan_plane_domain H.symm hD hDc hDk b hbJ hbdis hbcover.symm
  rw [hback] at hsphere
  have hallfinite := Graph.finite_all_faces_of_finite_source_pieces_jordan_boundary
    hD hDc hDk b hbJ hbdis hbcover.symm hJpoint hcutcl hplane
  have hallcount := Graph.all_faces_ncard_eq_source_piece_ncard_add_boundary_card
    hD hDc hDk b hbJ hbdis hbcover.symm hJpoint hcutcl hplane
  obtain ⟨B,hBb,_⟩ := exists_bounded_jordan_domain_decomposition hD hDc hDk b hbJ hbdis hbcover.symm
  obtain ⟨p,hpB⟩ := (hbJ B hBb).isConnected.nonempty
  have hpG : p ∈ Graph.pointSet G d := hGpoint.symm ▸ (hbcover ▸ mem_iUnion₂.mpr ⟨B,hBb,hpB⟩)
  have hGvertices : V(G).Nonempty := by
    rcases hpG with hpv | hpe
    · exact ⟨p,hpv⟩
    · obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp hpe
      obtain ⟨x,y,hl⟩ := Graph.exists_isLink_of_mem_edgeSet ha
      exact ⟨x,hl.left_mem⟩
  let : J.Finite := hJfin
  have hweak := hJdraw.weak_curved_planar_euler (hV.symm ▸ hGvertices) hallfinite
  rw [hallcount] at hweak
  have hQcE : E(Q).ncard = T.card := by rw [hQE];simp
  have hQcV : V(Q).ncard = (connectedComponentIn (C \ K) '' (C \ K)).ncard := by
    rw [hQV]
    exact relative_cut_component_ncard C K
  have hplaneCard : (connectedComponentIn (C \ K) '' (C \ K)).ncard =
      (connectedComponentIn (D \ ⋃ B ∈ T,B) '' (D \ ⋃ B ∈ T,B)).ncard := by
    have hh := H.component_range_encard (C \ K)
    rw [hCutImage] at hh
    exact congrArg ENat.toNat hh
  have hbound : (E(Q).ncard : ℤ)-V(Q).ncard ≤ (b.card : ℤ)-2 := by
    rw [hQcE,hQcV,hplaneCard]
    omega
  have hEuler : (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((sphereConnectivity C).toNat : ℤ)-2 := by
    rw [hsphere]
    simpa only [ENat.toNat_natCast] using hbound
  exact ⟨hcomplex,Q,hQfin,hQconn,hQV,hQE,hQInc,hQcE,hQcV,hEuler⟩
end MCWDClassification
