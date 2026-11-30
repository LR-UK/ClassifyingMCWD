module
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
open Set Metric Schoenflies
open scoped Topology Graph
namespace MCWDClassification
open EremenkosConjecture

/-- The existing square-chain / outer-face proof, retaining its finite
polygonal boundary rather than discarding it. The hypotheses still require
an enclosing full compact set; this is not arbitrary multiply connected
regular exhaustion. `IsPolygonal` supplies an actual finite vertex list.

Proof reused from EremenkosConjecture.JordanNeighbourhood, with the same
square family, graph and face cycle and one additional return field. -/
theorem exists_polygonal_jordan_neighbourhood_within_full_compact {K M : Set Plane}
    (hK : IsCompact K) (hconn : IsConnected K) (hM : IsCompact M)
    (hfull : IsConnected Mᶜ) (hKM : K ⊆ interior M) :
    ∃ L : Set Plane, IsCompact L ∧ IsConnected L ∧ IsConnected Lᶜ ∧
      K ⊆ interior L ∧ L ⊆ M ∧ IsJordanCurve (frontier L) ∧
      IsConnected (interior L) ∧ L = closure (interior L) ∧
      IsPolygonal (frontier L) := by
  classical
  obtain ⟨r, N, c, hr, hstep, hcover, hsub⟩ :=
    exists_square_chain_cover hK hconn isOpen_interior hKM
  let G := familyChain c N N r 0
  have : G.Finite := familyChain_finite
  have hG : Graph.IsDrawing G segmentDrawing :=
    (familyOverlay_isDrawing hr).mono familyChain_le
  have h2 : G.IsTwoConnected := familyChain_isTwoConnected squaresTwoConnected hr
    (by simp) hstep
  have hGM : Graph.pointSet G segmentDrawing ⊆ M := by
    intro z hz
    obtain ⟨j, _, hj, hzj⟩ := exists_mem_frontier_of_mem_pointSet_familyChain hz
    have hj' : j ≤ N := by simpa using hj
    have hzsq : z ∈ Plane.closedSquare (c j) r :=
      (Plane.isClosed_closedSquare _ _).closure_eq ▸ hzj.1
    exact interior_subset (hsub j hj' hzsq)
  obtain ⟨base, hbase, hbu⟩ := Graph.exists_unbounded_face hG
  have hpoly : ∀ e ∈ E(G), IsPolygonal (Graph.edgeArc segmentDrawing e) := by
    intro e _
    rw [edgeArc_segmentDrawing]
    exact isPolygonal_segment _ _
  obtain ⟨e, u, v, D, hface⟩ := Graph.face_cycles' hG hpoly h2 base hbase
  let C := Graph.edgesCover segmentDrawing (e :: D)
  have hC : IsSeparating C := hface.isSeparating
  have hCpoly : IsPolygonal C :=
    hG.isPolygonal_edgesCover hpoly hface.isCycle.isWalk_cons (List.cons_ne_nil _ _)
  have hout : Graph.face G segmentDrawing base = outside C := by
    rcases hface.eq_inside_or_outside with hin | hout
    · exact False.elim (hbu (hin ▸ hC.isBounded_inside))
    · exact hout
  have hCM : C ⊆ M := (Graph.edgesCover_subset_pointSet
    (fun g hg => hface.isCycle.mem_edgeSet_cons hg)).trans hGM
  have hfill := jordan_fill_properties hC
  refine ⟨(outside C)ᶜ, hfill.1, hfill.2.1, hfill.2.2.1, ?_,
    jordan_fill_subset_full_compact hC hM hfull hCM,
    by rw [hfill.2.2.2.1]; exact hC.isJordanCurve,
    by rw [hfill.2.2.2.2]; exact hC.isConnected_inside,
    by rw [hfill.2.2.2.2]; exact jordan_fill_eq_closure_inside hC,
    by rw [hfill.2.2.2.1]; exact hCpoly⟩
  intro x hx
  obtain ⟨j, hj, hxj⟩ := hcover x hx
  have hjG : familySquare c N r j ≤ G := by
    simpa only [G, familyChain, Nat.zero_mul] using
      (Graph.le_chainUnion (G := familyOverlay c N r) (Γ := familySquare c N r)
        (i := 0) (m := N) (p := j) (fun _ _ _ => familySquare_le) (Nat.zero_le j)
        (by simpa using hj))
  have hfr : frontier (Plane.closedSquare (c j) r) ⊆ Graph.pointSet G segmentDrawing := by
    rw [← pointSet_familySquare hr hj]
    exact Graph.pointSet_mono hjG
  have hdis : Plane.openSquare (c j) r ⊆ (outside C)ᶜ := by
    intro z hz
    rw [← hout]
    exact notMem_face_of_mem_openSquare hfr hbu hz
  exact (Plane.isOpen_openSquare _ _).subset_interior_iff.mpr hdis hxj


/-- The same full-compact neighbourhood in the fixed linear complex-plane
coordinates, retaining its actual finite polygonal boundary. -/
theorem exists_polygonal_jordan_compact_neighbourhood (K U : Set ℂ)
    (hK : IsCompact K) (hconn : IsConnected K) (hfull : IsConnected Kᶜ)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ L : Set ℂ, IsCompact L ∧ IsConnected L ∧ IsConnected Lᶜ ∧
      K ⊆ interior L ∧ L ⊆ U ∧ IsComplexJordanCurve (frontier L) ∧
      IsConnected (interior L) ∧ L = closure (interior L) ∧
      Schoenflies.IsPolygonal (complexPlaneHomeomorph '' frontier L) := by
  let e := complexPlaneHomeomorph
  obtain ⟨M, hM, hMf, hKM, hMU⟩ := exists_full_compact_neighbourhood K U hK hfull hU hKU
  have hKp := hK.image e.continuous
  have hKpc := hconn.image e e.continuous.continuousOn
  have hMp := hM.image e.continuous
  have hMpf : IsConnected (e '' M)ᶜ := by
    rw [← e.image_compl]
    exact hMf.image e e.continuous.continuousOn
  have hKpM : e '' K ⊆ interior (e '' M) := by
    rw [← e.image_interior]
    exact image_mono hKM
  obtain ⟨L, hL, hLc, hLf, hKL, hLM, hJ, hLi, hLreg, hpoly⟩ :=
    exists_polygonal_jordan_neighbourhood_within_full_compact hKp hKpc hMp hMpf hKpM
  refine ⟨e ⁻¹' L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e.isCompact_preimage.mpr hL
  · rw [← e.image_symm]
    exact hLc.image e.symm e.symm.continuous.continuousOn
  · rw [← preimage_compl, ← e.image_symm]
    exact hLf.image e.symm e.symm.continuous.continuousOn
  · rw [← e.preimage_interior]
    exact fun z hz => hKL (mem_image_of_mem e hz)
  · intro z hz
    exact hMU (e.preimage_image M ▸ (show z ∈ e ⁻¹' (e '' M) from hLM hz))
  · change Schoenflies.IsJordanCurve (e '' frontier (e ⁻¹' L))
    rw [e.image_frontier, e.image_preimage]
    exact hJ
  · rw [← e.preimage_interior, ← e.image_symm]
    exact hLi.image e.symm e.symm.continuous.continuousOn
  · rw [← e.preimage_interior, ← e.preimage_closure, ← hLreg]

  · change Schoenflies.IsPolygonal (e '' frontier (e ⁻¹' L))
    rw [e.image_frontier, e.image_preimage]
    exact hpoly

end MCWDClassification
