module
public import MCWDClassification.TopologicalAxisCoordinateGerms
public import MCWDClassification.AxisProperArcDualGraph
public import MCWDClassification.PlaquedDualGraphConnected
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology Graph
namespace MCWDClassification
/-- Finite disjoint actual compact cut carriers combine without changing
ANY source point, proper arc or target label. Their original local axis
charts give actual union charts by excluding the OTHER compact carriers. -/
theorem finite_disjoint_proper_arc_network_union
    {ι : Type*} [Fintype ι] (H : ℂ ≃ₜ Plane) (C : Set ℂ)
    (K : ι → Set ℂ) (hK : ∀ i,IsCompact (K i))
    (hdis : Pairwise (Disjoint on K)) (T : ι → Finset (Set Plane))
    (hcover : ∀ i,(⋃ B ∈ T i,B) = H '' K i)
    (hcuts : ∀ i,∀ B ∈ T i,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (hpair : ∀ i,∀ B ∈ T i,∀ D ∈ T i,B ≠ D → Disjoint B D)
    (haxis : ∀ i,∀ p ∈ K i,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K i ↔ (e w).re = 0) :
    IsCompact (⋃ i,K i) ∧
    ∃ F : Finset (Set Plane),(⋃ B ∈ F,B) = H '' (⋃ i,K i) ∧
      (∀ B ∈ F,∃! i,B ∈ T i) ∧
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) ∧
      (∀ B ∈ F,∀ D ∈ F,B ≠ D → Disjoint B D) ∧
      ∀ p ∈ ⋃ i,K i,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ ⋃ i,K i ↔ (e w).re = 0 := by
  classical
  have hsub (i : ι) {B : Set Plane} (hB : B ∈ T i) : B ⊆ H '' K i := by
    intro x hx
    rw [← hcover i]
    exact mem_iUnion₂.mpr ⟨B,hB,hx⟩
  have hcross {i j : ι} (hij : i ≠ j) {B D : Set Plane} (hB : B ∈ T i) (hD : D ∈ T j) :
      Disjoint B D := by
    apply disjoint_left.mpr
    intro x hxB hxD
    obtain ⟨p,hp,hpx⟩ := hsub i hB hxB
    obtain ⟨q,hq,hqx⟩ := hsub j hD hxD
    have hpq : p = q := H.injective (hpx.trans hqx.symm)
    exact disjoint_left.mp (hdis hij) hp (hpq.symm ▸ hq)
  let F := Finset.univ.biUnion T
  have hmem {B : Set Plane} : B ∈ F ↔ ∃ i,B ∈ T i := by simp only [F,Finset.mem_biUnion,Finset.mem_univ,true_and]
  refine ⟨isCompact_iUnion hK,F,?_,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro hx
      obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi⟩ := hmem.mp hB
      obtain ⟨p,hp,hpx⟩ := hsub i hi hxB
      exact ⟨p,mem_iUnion.mpr ⟨i,hp⟩,hpx⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      obtain ⟨B,hB,hpB⟩ := mem_iUnion₂.mp ((hcover i).symm ▸ mem_image_of_mem H hi)
      exact mem_iUnion₂.mpr ⟨B,hmem.mpr ⟨i,hB⟩,hpB⟩
  · intro B hB
    obtain ⟨i,hi⟩ := hmem.mp hB
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hij
    obtain ⟨p,q,_,harc,_⟩ := hcuts i B hi
    exact disjoint_left.mp (hcross (Ne.symm hij) hi hj) harc.left_mem harc.left_mem
  · intro B hB
    obtain ⟨i,hi⟩ := hmem.mp hB
    exact hcuts i B hi
  · intro B hB D hD hBD
    obtain ⟨i,hi⟩ := hmem.mp hB
    obtain ⟨j,hj⟩ := hmem.mp hD
    by_cases hij : i = j
    · subst j
      exact hpair i B hi D hj hBD
    · exact hcross hij hi hj
  · intro p hp hpC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨e,hpe,he0,hea⟩ := haxis i p hi hpC
    let D := ⋃ j ∈ Finset.univ.erase i,K j
    have hDc : IsClosed D := isClosed_biUnion_finset (fun j _ => (hK j).isClosed)
    have hpD : p ∉ D := by
      rintro hpD
      obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp hpD
      exact disjoint_left.mp (hdis (Finset.mem_erase.mp hj).1.symm) hi hpj
    apply exists_axis_coordinate_of_eventually_eq e hpe he0 hea
    filter_upwards [hDc.isOpen_compl.mem_nhds hpD] with w hw
    constructor
    · intro hwi
      exact mem_iUnion.mpr ⟨i,hwi⟩
    · intro hwU
      obtain ⟨j,hj⟩ := mem_iUnion.mp hwU
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact False.elim (hw (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩,hj⟩))

/-- Connectedness of the actual finite source dual for an axis-charted
proper-arc network, including polygonal corners. No dual or adjacency
conclusion is supplied as a geometric input. -/
theorem exists_connected_dual_graph_of_axis_proper_arcs
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) :
    ∃ Q : Graph (Set C) (Set Plane),Q.Finite ∧ Q.Connected ∧
      V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
        ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ∧
      E(Q) = (T : Set (Set Plane)) ∧
      ∀ B S,Q.Inc B S ↔ B ∈ T ∧ S ∈ V(Q) ∧
        (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S := by
  let : LocallyConnectedSpace C := hC.locallyConnectedSpace
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc.isPreconnected
  let : Nonempty C := hCc.nonempty.to_subtype
  obtain ⟨Q,hfin,hV,hE,hInc⟩ := exists_dual_graph_of_axis_proper_arcs H hC hCc.isPreconnected T hcover hcuts haxis
  let : Q.Finite := hfin
  obtain ⟨hUnion,hgeom,hP⟩ := axis_proper_arc_relative_plaqued_cover H hC T hcover hcuts haxis
  have hconn := connected_dual_of_connected_plaqued_family T
    (fun B => (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B))
    (fun B hB => (hgeom B hB).1) (fun B hB => (hgeom B hB).2) hP Q (by rwa [hUnion]) hInc
  exact ⟨Q,hfin,hconn,hV,hE,hInc⟩
end MCWDClassification
