module
/- Selected original OneManifoldClassification; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceGraphPathRecognitionPort
public import MCWDClassification.SurfaceCircleArcComplementPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CircleManifoldClassification

@[expose] public section
open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace DifferentialGeometry.Topology.PiecewiseLinear


open Classical in
noncomputable def polygonPathFaces (J : PolygonalCircle) :
    Finset (Finset (ZMod J.n)) :=
  (Finset.univ : Finset (Fin (J.n - 1))).biUnion fun i =>
    ({(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)} :
      Finset (ZMod J.n)).powerset.filter (·.Nonempty)

open Classical in
theorem mem_polygonPathFaces_iff (J : PolygonalCircle) {s : Finset (ZMod J.n)} :
    s ∈ polygonPathFaces J ↔
      s.Nonempty ∧ ∃ i : Fin (J.n - 1),
        s ⊆ {(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)} := by
  simp [polygonPathFaces, and_comm]

open Classical in
theorem mem_edgeFaces_of_mem_polygonPathFaces (J : PolygonalCircle) {s : Finset (ZMod J.n)}
    (hs : s ∈ polygonPathFaces J) : s ∈ J.edgeFaces := by
  obtain ⟨hsne, i, hsi⟩ := (mem_polygonPathFaces_iff J).mp hs
  apply J.mem_edgeFaces_iff.mpr
  refine ⟨hsne, (i.val : ZMod J.n), ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hsi

open Classical in
noncomputable def polygonPathPlaneComplex (J : PolygonalCircle) : PlaneComplex where
  Vertex := ZMod J.n
  position := J.vertex
  position_injective := J.vertex_injective
  simplexes := polygonPathFaces J
  nonempty_of_mem := fun s hs => (mem_polygonPathFaces_iff J).mp hs |>.1
  card_le_three := by
    intro s hs
    obtain ⟨_, i, hsi⟩ := (mem_polygonPathFaces_iff J).mp hs
    have hp : ({(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)} :
        Finset (ZMod J.n)).card ≤ 2 := by
      rcases Finset.card_pair_eq_one_or_two (a := (i.val : ZMod J.n))
        (b := ((i.val + 1 : ℕ) : ZMod J.n)) with h | h <;> omega
    exact (Finset.card_le_card hsi).trans hp |>.trans (by omega)
  down_closed := by
    intro s hs t hts ht
    obtain ⟨_, i, hsi⟩ := (mem_polygonPathFaces_iff J).mp hs
    exact (mem_polygonPathFaces_iff J).mpr ⟨ht, i, hts.trans hsi⟩
  affineIndependent := by
    intro s hs
    exact J.edgeComplex.affineIndependent s (mem_edgeFaces_of_mem_polygonPathFaces J hs)
  face_inter := by
    intro s hs t ht
    exact J.edgeComplex.face_inter s (mem_edgeFaces_of_mem_polygonPathFaces J hs)
      t (mem_edgeFaces_of_mem_polygonPathFaces J ht)

open Classical in
theorem polygonPathCellCarrier_pair (J : PolygonalCircle) (i : Fin (J.n - 1)) :
    (polygonPathPlaneComplex J).cellCarrier
        ({(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)} : Finset (ZMod J.n)) =
      J.edgeSegment (i.val : ZMod J.n) := by
  change convexHull ℝ (J.vertex '' (({(i.val : ZMod J.n),
    ((i.val + 1 : ℕ) : ZMod J.n)} : Finset (ZMod J.n)) : Set (ZMod J.n))) = _
  rw [PolygonalCircle.edgeSegment, ← convexHull_pair]
  congr 1
  rw [Finset.coe_pair, Set.image_pair]
  simp only [Nat.cast_add, Nat.cast_one]

open Classical in
theorem polygonPathPlaneComplex_support (J : PolygonalCircle) :
    (polygonPathPlaneComplex J).support = ProperChord.forwardArc (J := J) (J.n - 1) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [PlaneComplex.support] at hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨_, i, hsi⟩ := (mem_polygonPathFaces_iff J).mp hs
    simp only [ProperChord.forwardArc, Set.mem_iUnion]
    refine ⟨i, ?_⟩
    rw [← polygonPathCellCarrier_pair J i]
    exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsi)) hxs
  · intro x hx
    simp only [ProperChord.forwardArc, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    rw [PlaneComplex.support]
    simp only [Set.mem_iUnion]
    let s : Finset (ZMod J.n) :=
      {(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)}
    have hs : s ∈ polygonPathFaces J := by
      apply (mem_polygonPathFaces_iff J).mpr
      refine ⟨?_, i, Finset.Subset.rfl⟩
      simp [s]
    refine ⟨s, hs, ?_⟩
    rw [polygonPathCellCarrier_pair J i]
    exact hxi

open Classical in
theorem forwardArc_card_sub_one_eq_carrier_sdiff_open_lastEdge (J : PolygonalCircle) :
    ProperChord.forwardArc (J := J) (J.n - 1) =
      J.carrier \ (J.edgeSegment (((J.n - 1 : ℕ) : ZMod J.n)) \
        {J.vertex (((J.n - 1 : ℕ) : ZMod J.n)),
          J.vertex (((J.n - 1 : ℕ) : ZMod J.n) + 1)}) := by
  have hn := J.three_le
  let last : ZMod J.n := ((J.n - 1 : ℕ) : ZMod J.n)
  have hlastlt : J.n - 1 < J.n := by omega
  have hwrap : last + 1 = 0 := by
    calc
      last + 1 = ((J.n - 1 + 1 : ℕ) : ZMod J.n) := by
        simp only [last, Nat.cast_add, Nat.cast_one]
      _ = (J.n : ℕ) := by rw [Nat.sub_add_cancel (by omega)]
      _ = 0 := ZMod.natCast_self J.n
  change ProperChord.forwardArc (J := J) (J.n - 1) =
    J.carrier \ (J.edgeSegment last \ {J.vertex last, J.vertex (last + 1)})
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨ProperChord.forwardArc_subset_carrier (J := J) hx, ?_⟩
    rintro ⟨hxlast, hxends⟩
    simp only [ProperChord.forwardArc, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    have hne : last ≠ (i.val : ZMod J.n) := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlastlt,
        ZMod.val_natCast_of_lt (by omega : i.val < J.n)] at hv
      omega
    have hxpair := J.edgeSegment_inter_subset_endpoints hne ⟨hxlast, hxi⟩
    exact hxends hxpair
  · rintro x ⟨hxcarrier, hxnot⟩
    rw [PolygonalCircle.carrier] at hxcarrier
    simp only [Set.mem_iUnion] at hxcarrier
    obtain ⟨i, hxi⟩ := hxcarrier
    by_cases hi : i.val < J.n - 1
    · simp only [ProperChord.forwardArc, Set.mem_iUnion]
      exact ⟨⟨i.val, hi⟩, by simpa only [ZMod.natCast_zmod_val] using hxi⟩
    · have hival : i.val = J.n - 1 := by
        have hivlt := i.val_lt
        omega
      have hilast : i = last := by
        calc
          i = (i.val : ZMod J.n) := (ZMod.natCast_zmod_val i).symm
          _ = last := by rw [hival]
      rw [hilast] at hxi
      have hxends : x ∈ ({J.vertex last, J.vertex (last + 1)} : Set Plane) := by
        by_contra h
        exact hxnot ⟨hxi, h⟩
      rcases hxends with hx | hx
      · simp only [ProperChord.forwardArc, Set.mem_iUnion]
        let m : Fin (J.n - 1) := ⟨J.n - 2, by omega⟩
        refine ⟨m, ?_⟩
        subst x
        apply (J.vertex_mem_edgeSegment_iff last (m.val : ZMod J.n)).mpr
        right
        calc
          last = ((J.n - 2 + 1 : ℕ) : ZMod J.n) := by
            apply congrArg (fun q : ℕ => (q : ZMod J.n))
            omega
          _ = ((J.n - 2 : ℕ) : ZMod J.n) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
      · simp only [ProperChord.forwardArc, Set.mem_iUnion]
        let z : Fin (J.n - 1) := ⟨0, by omega⟩
        refine ⟨z, ?_⟩
        subst x
        rw [hwrap]
        have hz : (z.val : ZMod J.n) = 0 := by simp [z]
        rw [hz]
        exact left_mem_segment ℝ _ _

open Classical in
noncomputable def polygonPathComplex (J : PolygonalCircle) :
    Geometry.SimplicialComplex ℝ Plane :=
  simplicialComplexOfPlaneComplex (polygonPathPlaneComplex J)

theorem polygonPathComplex_faces_finite (J : PolygonalCircle) :
    (polygonPathComplex J).faces.Finite :=
  simplicialComplexOfPlaneComplex_faces_finite (polygonPathPlaneComplex J)

theorem polygonPathComplex_space (J : PolygonalCircle) :
    (polygonPathComplex J).space = ProperChord.forwardArc (J := J) (J.n - 1) :=
  (simplicialComplexOfPlaneComplex_space (polygonPathPlaneComplex J)).trans
    (polygonPathPlaneComplex_support J)

open Classical in
theorem polygonPathComplex_isPLBall (J : PolygonalCircle) :
    IsPLBall 1 (polygonPathComplex J).space := by
  rw [polygonPathComplex_space, forwardArc_card_sub_one_eq_carrier_sdiff_open_lastEdge]
  apply isPLBall_compl_openArc_of_isPLSphere_one (isPLSphere_one_carrier J)
  · exact Schoenflies.isArcBetween_segment (J.adjacent_ne _)
  · exact J.edgeSegment_subset_carrier _

open Classical in
noncomputable def polygonPathVertex (J : PolygonalCircle) (i : Fin J.n) :
    (polygonPathComplex J).vertices := by
  refine ⟨J.vertex (i.val : ZMod J.n), ?_⟩
  apply (mem_simplicialComplexOfPlaneComplex_faces_iff (polygonPathPlaneComplex J)).mpr
  change ∃ t : Finset (ZMod J.n), t ∈ polygonPathFaces J ∧
    {J.vertex (i.val : ZMod J.n)} = t.image J.vertex
  refine ⟨{(i.val : ZMod J.n)}, ?_, by simp⟩
  apply (mem_polygonPathFaces_iff J).mpr
  refine ⟨by simp, ?_⟩
  by_cases hi : i.val < J.n - 1
  · refine ⟨⟨i.val, hi⟩, ?_⟩
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst x
    exact Finset.mem_insert_self _ _
  · have hival : i.val = J.n - 1 := by
      have := i.isLt
      omega
    let m : Fin (J.n - 1) := ⟨J.n - 2, by have := J.three_le; omega⟩
    refine ⟨m, ?_⟩
    simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
    right
    rw [hival]
    apply congrArg (fun q : ℕ => (q : ZMod J.n))
    simp only [m]
    have := J.three_le
    omega

open Classical in
theorem polygonPathVertex_injective (J : PolygonalCircle) :
    Function.Injective (polygonPathVertex J) := by
  intro i j hij
  have hvertex := J.vertex_injective (congrArg Subtype.val hij)
  have hval := congrArg ZMod.val hvertex
  rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
  exact Fin.ext hval

open Classical in
theorem polygonPathVertex_surjective (J : PolygonalCircle) :
    Function.Surjective (polygonPathVertex J) := by
  intro w
  have hwface : ∃ t : Finset (ZMod J.n), t ∈ polygonPathFaces J ∧
      ({(w : Plane)} : Finset Plane) = t.image J.vertex :=
    (mem_simplicialComplexOfPlaneComplex_faces_iff (polygonPathPlaneComplex J)).mp w.2
  obtain ⟨t, ht, hwt⟩ := hwface
  obtain ⟨i, hi⟩ := (mem_polygonPathFaces_iff J).mp ht |>.1
  have hiv : J.vertex i ∈ t.image J.vertex := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [← hwt] at hiv
  have hiw : J.vertex i = w := by simpa using hiv
  let _ : NeZero J.n := ⟨by have := J.three_le; omega⟩
  let j : Fin J.n := ⟨i.val, i.val_lt⟩
  refine ⟨j, ?_⟩
  apply Subtype.ext
  change J.vertex (j.val : ZMod J.n) = w
  rw [show (j.val : ZMod J.n) = i by exact ZMod.natCast_zmod_val i]
  exact hiw

open Classical in
noncomputable def polygonPathVertexEquiv (J : PolygonalCircle) :
    Fin J.n ≃ (polygonPathComplex J).vertices :=
  Equiv.ofBijective (polygonPathVertex J)
    ⟨polygonPathVertex_injective J, polygonPathVertex_surjective J⟩

open Classical in
theorem polygonPathVertex_adj_succ (J : PolygonalCircle) (i : Fin (J.n - 1)) :
    (SimplicialComplex.edgeGraph (polygonPathComplex J)).Adj
      (polygonPathVertex J ⟨i.val, by have := J.three_le; omega⟩)
      (polygonPathVertex J ⟨i.val + 1, by have := J.three_le; omega⟩) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hv := congrArg (fun z : (polygonPathComplex J).vertices => (z : Plane)) h
    apply J.adjacent_ne (i.val : ZMod J.n)
    simpa only [polygonPathVertex, Nat.cast_add, Nat.cast_one] using hv
  · apply (mem_simplicialComplexOfPlaneComplex_faces_iff (polygonPathPlaneComplex J)).mpr
    refine ⟨({(i.val : ZMod J.n), ((i.val + 1 : ℕ) : ZMod J.n)} :
      Finset (ZMod J.n)), ?_, ?_⟩
    · apply (mem_polygonPathFaces_iff J).mpr
      exact ⟨by simp, i, Finset.Subset.rfl⟩
    · ext x
      simp [polygonPathVertex, polygonPathPlaneComplex]

open Classical in
theorem polygonPathEdgeGraph_connected (J : PolygonalCircle) :
    (SimplicialComplex.edgeGraph (polygonPathComplex J)).Connected := by
  have hreachNat (k : ℕ) (hk : k < J.n) :
      (SimplicialComplex.edgeGraph (polygonPathComplex J)).Reachable
        (polygonPathVertex J ⟨0, by have := J.three_le; omega⟩)
        (polygonPathVertex J ⟨k, hk⟩) := by
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
        exact (ih (by omega)).trans (by
          simpa only using (polygonPathVertex_adj_succ J ⟨k, by omega⟩).reachable)
  let _ : Nonempty (polygonPathComplex J).vertices :=
    ⟨polygonPathVertex J ⟨0, by have := J.three_le; omega⟩⟩
  constructor
  intro u v
  let i := (polygonPathVertexEquiv J).symm u
  let j := (polygonPathVertexEquiv J).symm v
  have hi : polygonPathVertex J i = u := (polygonPathVertexEquiv J).apply_symm_apply u
  have hj : polygonPathVertex J j = v := (polygonPathVertexEquiv J).apply_symm_apply v
  rw [← hi, ← hj]
  exact (hreachNat i.val i.isLt).symm.trans (hreachNat j.val j.isLt)

open Classical in
theorem polygonPathEdgeGraph_neighborSet_ncard_eq_one_or_two
    (J : PolygonalCircle) (v : (polygonPathComplex J).vertices) :
    ((SimplicialComplex.edgeGraph (polygonPathComplex J)).neighborSet v).ncard = 1 ∨
      ((SimplicialComplex.edgeGraph (polygonPathComplex J)).neighborSet v).ncard = 2 := by
  let _ : Finite (polygonPathComplex J).faces := (polygonPathComplex_faces_finite J).to_subtype
  have hman := (polygonPathComplex_isPLBall J).isCombinatorialManifoldWithBoundary
  rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
  rcases (isCombinatorialManifoldWithBoundary_one_iff
    (polygonPathComplex J)).mp hman |>.2 v v.2 with h | h
  · exact Or.inl (Set.ncard_eq_one.mpr h)
  · exact Or.inr (Set.ncard_eq_two.mpr h)

open Classical in
theorem polygonPathEdgeGraph_exists_degree_one (J : PolygonalCircle) :
    ∃ v : (polygonPathComplex J).vertices,
      ((SimplicialComplex.edgeGraph (polygonPathComplex J)).neighborSet v).ncard = 1 := by
  let _ : Finite (polygonPathComplex J).faces := (polygonPathComplex_faces_finite J).to_subtype
  by_contra hleaf
  push Not at hleaf
  have hdegree (v : (polygonPathComplex J).vertices) :
      ((SimplicialComplex.edgeGraph (polygonPathComplex J)).neighborSet v).ncard = 2 :=
    (polygonPathEdgeGraph_neighborSet_ncard_eq_one_or_two J v).resolve_left (hleaf v)
  have hman : IsCombinatorialManifold 1 (polygonPathComplex J) := by
    apply (isCombinatorialManifold_one_iff (polygonPathComplex J)).mpr
    refine ⟨?_, ?_⟩
    · intro s hs
      simpa using (polygonPathComplex_isPLBall J).isCombinatorialManifoldWithBoundary.card_le _ hs
    · intro x hx
      have hd := hdegree (⟨x, hx⟩ : (polygonPathComplex J).vertices)
      rw [SimplicialComplex.ncard_neighborSet_edgeGraph] at hd
      exact Set.ncard_eq_two.mp hd
  exact (polygonPathComplex_isPLBall J).not_isPLSphere
    (isPLSphere_one_of_edgeGraph_connected (polygonPathComplex J) hman
      (polygonPathEdgeGraph_connected J))

open Classical in
theorem exists_polygonPathEdgeGraphIso (J : PolygonalCircle) :
    Nonempty (SimpleGraph.pathGraph J.n ≃g
      SimplicialComplex.edgeGraph (polygonPathComplex J)) := by
  let _ : Finite (polygonPathComplex J).faces := (polygonPathComplex_faces_finite J).to_subtype
  let _ : Fintype (polygonPathComplex J).vertices :=
    (SimplicialComplex.finite_vertices (polygonPathComplex J)).fintype
  obtain ⟨e⟩ :=
    (SimplicialComplex.edgeGraph
      (polygonPathComplex J)).exists_pathGraphIsoOfConnectedDegreeOneOrTwo
      (polygonPathEdgeGraph_connected J)
      (polygonPathEdgeGraph_neighborSet_ncard_eq_one_or_two J)
      (polygonPathEdgeGraph_exists_degree_one J)
  have hcard : Fintype.card (polygonPathComplex J).vertices = J.n := by
    rw [← Fintype.card_congr (polygonPathVertexEquiv J)]
    simp
  rw [hcard] at e
  exact ⟨e⟩

open Classical in
theorem isPLBall_one_of_edgeGraph_connected_of_exists_degree_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 1 K)
    (hconn : (SimplicialComplex.edgeGraph K).Connected)
    (hleaf : ∃ v, ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 1) :
    IsPLBall 1 K.space := by
  let _ : Fintype K.vertices := (SimplicialComplex.finite_vertices K).fintype
  have hdegree (v : K.vertices) :
      ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 1 ∨
        ((SimplicialComplex.edgeGraph K).neighborSet v).ncard = 2 := by
    rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
    rcases (isCombinatorialManifoldWithBoundary_one_iff K).mp hK |>.2 v v.2 with h | h
    · exact Or.inl (Set.ncard_eq_one.mpr h)
    · exact Or.inr (Set.ncard_eq_two.mpr h)
  obtain ⟨eK⟩ :=
    (SimplicialComplex.edgeGraph K).exists_pathGraphIsoOfConnectedDegreeOneOrTwo
      hconn hdegree hleaf
  have htwo : 2 ≤ Fintype.card K.vertices := by
    obtain ⟨v, hv⟩ := hleaf
    have hne : ((SimplicialComplex.edgeGraph K).neighborSet v).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hv]; decide)
    obtain ⟨w, hw⟩ := hne
    change (SimplicialComplex.edgeGraph K).Adj v w at hw
    exact Nat.succ_le_iff.mpr (Fintype.one_lt_card_iff.mpr ⟨v, w, hw.ne⟩)
  by_cases hcard : Fintype.card K.vertices = 2
  · let i0 : Fin (Fintype.card K.vertices) := ⟨0, by omega⟩
    let i1 : Fin (Fintype.card K.vertices) := ⟨1, by omega⟩
    let a : K.vertices := eK i0
    let b : K.vertices := eK i1
    have hi01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp only [i0, i1] at this
      omega
    have hab : a ≠ b := eK.injective.ne hi01
    have hadj : (SimplicialComplex.edgeGraph K).Adj a b := by
      apply eK.map_rel_iff.mpr
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl (by simp [i0, i1])
    have hvertices (v : K.vertices) : v = a ∨ v = b := by
      obtain ⟨i, rfl⟩ := eK.surjective v
      have hi : i = i0 ∨ i = i1 := by
        have hival : i.val = 0 ∨ i.val = 1 := by
          have := i.isLt
          omega
        rcases hival with hival | hival
        · left
          apply Fin.ext
          simpa only [i0] using hival
        · right
          apply Fin.ext
          simpa only [i1] using hival
      exact hi.imp (congrArg eK) (congrArg eK)
    have hspace : K.space = segment ℝ (a : E) (b : E) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
        rw [← convexHull_pair]
        apply convexHull_mono _ hxs
        intro z hzs
        have hzvertex : z ∈ K.vertices :=
          K.down_closed hs (Finset.singleton_subset_iff.mpr hzs) (Finset.singleton_nonempty z)
        rcases hvertices ⟨z, hzvertex⟩ with hz | hz
        · left
          exact congrArg Subtype.val hz
        · right
          exact congrArg Subtype.val hz
      · rw [← convexHull_pair]
        simpa only [Finset.coe_pair] using K.convexHull_subset_space hadj.2
    rw [hspace]
    exact isPLBall_segment (fun h => hab (Subtype.ext h))
  · have hthree : 3 ≤ Fintype.card K.vertices := by omega
    obtain ⟨J, hJn⟩ := exists_polygonalCircle_n hthree
    let _ : Finite (polygonPathComplex J).faces :=
      (polygonPathComplex_faces_finite J).to_subtype
    obtain ⟨eJ⟩ := exists_polygonPathEdgeGraphIso J
    rw [hJn] at eJ
    let e := eK.symm.trans eJ
    exact (polygonPathComplex_isPLBall J).of_isPLHomeomorphOn
      (isPLHomeomorphOn_of_edgeGraphIso K (polygonPathComplex J)
        (fun s hs => hK.card_le K hs)
        (fun t ht =>
          (polygonPathComplex_isPLBall J).isCombinatorialManifoldWithBoundary.card_le
            (polygonPathComplex J) ht) e).symm

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathFaces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_polygonPathFaces_iff
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_edgeFaces_of_mem_polygonPathFaces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathPlaneComplex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathCellCarrier_pair
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathPlaneComplex_support
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.forwardArc_card_sub_one_eq_carrier_sdiff_open_lastEdge
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathComplex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathComplex_faces_finite
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathComplex_space
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathComplex_isPLBall
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathVertex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathVertex_injective
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathVertex_surjective
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathVertexEquiv
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathVertex_adj_succ
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathEdgeGraph_connected
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathEdgeGraph_neighborSet_ncard_eq_one_or_two
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.polygonPathEdgeGraph_exists_degree_one
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_polygonPathEdgeGraphIso
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_one_of_edgeGraph_connected_of_exists_degree_one
