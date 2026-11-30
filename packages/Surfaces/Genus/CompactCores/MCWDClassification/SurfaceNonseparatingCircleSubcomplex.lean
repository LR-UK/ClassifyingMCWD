module
/- Exposes the exact circle subcomplex already constructed in the
checked original nonseparating-circle proof. Only its existential output
and tuple are extended; the original construction and complement proof
are retained. Original proof: qinz1yang/differential-geometry
bafefb7ce5ce7e40417641d67e6e95727b7bba1f, Apache-2.0. -/
public import MCWDClassification.SurfaceNonseparatingCirclePort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifold.exists_nonseparating_circle_subcomplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space) (hχ : eulerChar K ≠ 2) :
    ∃ (G : Geometry.SimplicialComplex ℝ E) (hGfin : G.faces.Finite),
      letI : Finite G.faces := hGfin.to_subtype
      G.faces ⊆ K.faces ∧ IsCombinatorialManifold 1 G ∧ IsConnected G.space ∧
      IsPLSphere 1 G.space ∧ IsPreconnected (K.space \ G.space) := by
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  have hFFinite : Set.Finite {s : Finset E | s ∈ K.faces ∧ s.card = 3} :=
    (Set.toFinite K.faces).subset fun _ h => h.1
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = 3} := hFFinite.to_subtype
  obtain ⟨T, hT, hTree⟩ := exists_edgeGraph_spanningTree K hconn
  have hD := dualCotreeGraph_connected K hK hconn hT hTree
  obtain ⟨Ts, hTs, hTsTree⟩ := hD.exists_isTree_le
  obtain ⟨s, t, hst, hnst⟩ : ∃ s t, (dualCotreeGraph K T).Adj s t ∧ ¬ Ts.Adj s t := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hle : dualCotreeGraph K T ≤ Ts := fun a b h => hne a b h
    have hcard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hle)
    have htreeCard : T.edgeSet.ncard + 1 = K.vertices.ncard := by
      simpa using (SimpleGraph.isTree_iff_connected_and_card.mp hTree).2
    have hTsCard : Ts.edgeSet.ncard + 1 =
        Nat.card {s : Finset E // s ∈ K.faces ∧ s.card = 3} := by
      simpa using (SimpleGraph.isTree_iff_connected_and_card.mp hTsTree).2
    have htreeEdgeLe : T.edgeSet.ncard ≤
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex 2).card := by
      rw [← ncard_edgeSet_edgeGraph_eq_facesOfCard_two K]
      exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hT)
    rw [ncard_edgeSet_dualCotreeGraph K hK hT] at hcard
    rw [natCard_topFaces_eq_facesOfCard_three K] at hTsCard
    rw [ncard_vertices_eq_facesOfCard_one K] at htreeCard
    have hle2 := hK.faceEulerChar_le_two K hconn
    have hEuler := SimplicialComplex.faceEulerChar_eq_of_card_le_three
      K.toPreAbstractSimplicialComplex (fun s hs => by simpa using hK.card_le K hs)
    apply hχ
    change SimplicialComplex.faceEulerChar K.toPreAbstractSimplicialComplex = 2
    rw [hEuler] at hle2 ⊢
    omega
  have hface := dualGraph_sharedFace_mem_facesOfCard_two K hst.1
  rw [SimplicialComplex.mem_facesOfCard] at hface
  obtain ⟨a, b, hab, habeq⟩ := Finset.card_eq_two.mp hface.2
  have haK : ({a} : Finset E) ∈ K.faces :=
    K.down_closed hface.1 (by rw [habeq]; simp) (Finset.singleton_nonempty a)
  have hbK : ({b} : Finset E) ∈ K.faces :=
    K.down_closed hface.1 (by rw [habeq]; simp) (Finset.singleton_nonempty b)
  let u : K.vertices := ⟨a, haK⟩
  let w : K.vertices := ⟨b, hbK⟩
  have hfu : edgeGraphFace K s(u, w) = s.1 ∩ t.1 := by
    rw [habeq]
    simp only [edgeGraphFace, Sym2.map_mk, Sym2.toFinset_mk_eq]
    rfl
  have hadj : (SimplicialComplex.edgeGraph K).Adj u w :=
    ⟨fun h => hab (congrArg Subtype.val h), by
      change ({a, b} : Finset E) ∈ K.faces
      rw [← habeq]
      exact hface.1⟩
  have hnT : ¬ T.Adj u w := by
    intro h
    exact hst.2 (hfu ▸ ⟨s(u, w), T.mem_edgeSet.mpr h, rfl⟩)
  obtain ⟨q⟩ := hTree.connected.preconnected w u
  let c := SimpleGraph.Walk.cons hadj (q.bypass.mapLe hT)
  have hc : c.IsCycle := by
    refine (SimpleGraph.Walk.cons_isCycle_iff _ hadj).mpr ⟨q.bypass_isPath.mapLe hT, ?_⟩
    intro hmem
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem
    exact hnT (T.mem_edgeSet.mp (q.bypass.edges_subset_edgeSet hmem))
  have hcedges : ∀ e ∈ c.edges, e = s(u, w) ∨ e ∈ T.edgeSet := by
    intro e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    exact he.imp_right fun he => q.bypass.edges_subset_edgeSet he
  let A : Set (Finset E) := {f | ∃ e ∈ c.edges, f = edgeGraphFace K e}
  let G := subcomplexGeneratedBy K A
  let _ : Finite G.faces := (subcomplexGeneratedBy_faces_finite K A).to_subtype
  have hAK : ∀ e ∈ c.edges, edgeGraphFace K e ∈ K.faces := fun e he =>
    ((SimplicialComplex.mem_facesOfCard _).mp
      (edgeGraphFace_mem_facesOfCard_two K (c.edges_subset_edgeSet he))).1
  have hA2 : ∀ f ∈ K.faces ∩ A, f.card = 2 := by
    rintro f ⟨-, e, he, rfl⟩
    exact ((SimplicialComplex.mem_facesOfCard _).mp
      (edgeGraphFace_mem_facesOfCard_two K (c.edges_subset_edgeSet he))).2
  have hGfaces : G.faces ⊆ K.faces := subcomplexGeneratedBy_faces_subset K A
  have hGcard : ∀ f ∈ G.faces, f.card ≤ 2 := by
    intro f hf
    obtain ⟨g, -, hfg, hg⟩ := exists_face_superset_card_eq_subcomplexGeneratedBy K A hA2 hf
    exact hg ▸ Finset.card_le_card hfg
  have hG2 {f : Finset E} (hf : f.card = 2) : f ∈ G.faces ↔ f ∈ K.faces ∩ A :=
    mem_subcomplexGeneratedBy_faces_of_card K A hA2 hf
  have hGedge : ∀ f ∈ G.faces, f.card = 2 → f = s.1 ∩ t.1 ∨ f ∈ spanningTreeFaces K T := by
    intro f hf hfc
    obtain ⟨-, e, he, rfl⟩ := (hG2 hfc).mp hf
    rcases hcedges e he with rfl | heT
    · exact Or.inl hfu
    · exact Or.inr ⟨e, heT, rfl⟩
  have hpair_mem {p₁ p₂ q₁ q₂ : E} (hp : p₁ ≠ p₂) (heq : ({p₁, p₂} : Finset E) = {q₁, q₂}) :
      (p₁ = q₁ ∧ p₂ = q₂) ∨ (p₁ = q₂ ∧ p₂ = q₁) := by
    have h1 : p₁ ∈ ({q₁, q₂} : Finset E) := heq ▸ by simp
    have h2 : p₂ ∈ ({q₁, q₂} : Finset E) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl
    · exact Or.inl ⟨rfl, h2.resolve_left hp.symm⟩
    · exact Or.inr ⟨rfl, h2.resolve_right hp.symm⟩
  have hG1 : IsCombinatorialManifold 1 G := by
    refine (isCombinatorialManifold_one_iff G).mpr ⟨hGcard, fun v hv => ?_⟩
    obtain ⟨f, ⟨-, e, he, rfl⟩, hvf, -⟩ := hv
    have hvmem : v ∈ edgeGraphFace K e := hvf (Finset.mem_singleton_self v)
    obtain ⟨v', hv'e, rfl⟩ : ∃ v' : K.vertices, v' ∈ e ∧ (v' : E) = v := by
      induction e using Sym2.ind with
      | _ y z =>
        simp only [edgeGraphFace, Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert,
          Finset.mem_singleton] at hvmem
        rcases hvmem with rfl | rfl
        · exact ⟨y, Sym2.mem_mk_left y z, rfl⟩
        · exact ⟨z, Sym2.mem_mk_right y z, rfl⟩
    have hv'supp : v' ∈ c.support := by
      induction e using Sym2.ind with
      | _ y z =>
        rcases Sym2.mem_iff.mp hv'e with rfl | rfl
        · exact c.fst_mem_support_of_mem_edges he
        · exact c.snd_mem_support_of_mem_edges he
    have hN : {x : E | x ≠ (v' : E) ∧ {(v' : E), x} ∈ G.faces} =
        Subtype.val '' (c.toSubgraph.neighborSet v') := by
      ext x
      constructor
      · rintro ⟨hxv, hx⟩
        have hxc : ({(v' : E), x} : Finset E).card = 2 := Finset.card_pair hxv.symm
        obtain ⟨-, e', he', hxe'⟩ := (hG2 hxc).mp hx
        induction e' using Sym2.ind with
        | _ y z =>
          simp only [edgeGraphFace, Sym2.map_mk, Sym2.toFinset_mk_eq] at hxe'
          rcases hpair_mem hxv.symm hxe' with ⟨hy, hz⟩ | ⟨hz, hy⟩
          · have hyv : y = v' := Subtype.ext hy.symm
            subst hyv
            exact ⟨z, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he', hz.symm⟩
          · have hzv : z = v' := Subtype.ext hz.symm
            subst hzv
            have hadj' : c.toSubgraph.Adj z y :=
              SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr (by rwa [Sym2.eq_swap])
            exact ⟨y, hadj', hy.symm⟩
      · rintro ⟨z, hz, rfl⟩
        have hzadj : c.toSubgraph.Adj v' z := hz
        have hKadj := hzadj.adj_sub
        refine ⟨fun h => hKadj.1 (Subtype.ext h).symm, ?_⟩
        rw [hG2 (Finset.card_pair fun h => hKadj.1 (Subtype.ext h))]
        refine ⟨hKadj.2, s(v', z), SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hzadj, ?_⟩
        simp only [edgeGraphFace, Sym2.map_mk, Sym2.toFinset_mk_eq]
    have hNcard : (Subtype.val '' (c.toSubgraph.neighborSet v')).ncard = 2 := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hc.ncard_neighborSet_toSubgraph_eq_two hv'supp
    rw [hN]
    exact Set.ncard_eq_two.mp hNcard
  have hGspace : G.space =
      insert (u : E) (⋃ e ∈ c.edges, convexHull ℝ (edgeGraphFace K e : Set E)) := by
    rw [subcomplexGeneratedBy_space]
    ext z
    simp only [mem_iUnion, mem_insert_iff, exists_prop, mem_inter_iff]
    constructor
    · rintro ⟨f, ⟨-, e, he, rfl⟩, hz⟩
      exact Or.inr ⟨e, he, hz⟩
    · rintro (hz | ⟨e, he, hz⟩)
      · have hfirst : s(u, w) ∈ c.edges := by simp [c]
        refine ⟨_, ⟨hAK _ hfirst, s(u, w), hfirst, rfl⟩, subset_convexHull ℝ _ ?_⟩
        simp only [edgeGraphFace, Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.coe_insert,
          Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
        exact Or.inl hz
      · exact ⟨_, ⟨hAK e he, e, he, rfl⟩, hz⟩
  have hGconn : IsConnected G.space := by
    rw [hGspace]
    exact ⟨insert_nonempty _ _, isPreconnected_insert_biUnion_convexHull_edgeGraphFace K c⟩
  have hGsph : IsPLSphere 1 G.space :=
    isPLSphere_one_of_edgeGraph_connected G hG1 (edgeGraph_connected_of_isConnected_space G hGconn)
  refine ⟨G, Set.toFinite G.faces, hGfaces, hG1, hGconn, hGsph, ?_⟩
  set F := K.space \ G.space with hFdef
  have hopenF : ∀ σ ∈ K.faces, σ ∉ G.faces → openSimplex σ ⊆ F := fun σ hσ hσG x hx =>
    ⟨K.convexHull_subset_space hσ (openSimplex_subset_convexHull σ hx),
      notMem_space_of_notMem_faces hGfaces hσ hσG hx⟩
  have htriG : ∀ r : {s : Finset E // s ∈ K.faces ∧ s.card = 3}, r.1 ∉ G.faces := by
    intro r hr
    have := hGcard _ hr
    have := r.2.2
    omega
  have hclosure {σ τ : Finset E} (hτ : τ.Nonempty) (hστ : σ ⊆ τ) {x : E}
      (hx : x ∈ openSimplex σ) : x ∈ closure (openSimplex τ) :=
    convexHull_subset_closure_openSimplex hτ
      (convexHull_mono (Finset.coe_subset.mpr hστ) (openSimplex_subset_convexHull σ hx))
  have hjoin {τ : Finset E} (x : E) (hx : x ∈ closure (openSimplex τ)) :
      IsPreconnected (openSimplex τ ∪ {x}) :=
    (convex_openSimplex τ).isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.mpr hx))
  obtain ⟨x₁, hx₁⟩ := hconn.nonempty
  obtain ⟨σ₁, hσ₁, -⟩ := exists_face_mem_openSimplex K hx₁
  obtain ⟨τ₁, hτ₁, -, hτ₁card⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq hσ₁
  obtain ⟨r₀, -⟩ : ∃ r₀ : {s : Finset E // s ∈ K.faces ∧ s.card = 3}, r₀.1 = τ₁ :=
    ⟨⟨τ₁, hτ₁, hτ₁card⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ openSimplex r₀.1 :=
    ⟨_, centroid_mem_openSimplex (K.nonempty_of_mem_faces r₀.2.1)⟩
  have htri : ∀ r : {s : Finset E // s ∈ K.faces ∧ s.card = 3},
      openSimplex r.1 ⊆ connectedComponentIn F x₀ := by
    intro r
    obtain ⟨p⟩ := hTsTree.connected.preconnected r r₀
    induction p with
    | @nil v =>
      exact (convex_openSimplex _).isPreconnected.subset_connectedComponentIn hx₀
        (hopenF _ v.2.1 (htriG v))
    | @cons r r' _ hrr' p ih =>
      obtain ⟨hdual, hnotT⟩ := hTs hrr'
      have hf := dualGraph_sharedFace_mem_facesOfCard_two K hdual
      rw [SimplicialComplex.mem_facesOfCard] at hf
      have hfG : r.1 ∩ r'.1 ∉ G.faces := by
        intro hfG
        rcases hGedge _ hfG hf.2 with hfe | hfT
        · apply hnst
          have hshared : dualGraphSharedFace K s(r, r') = dualGraphSharedFace K s(s, t) := by
            simpa [dualGraphSharedFace] using hfe
          have heq := dualGraphSharedFace_injOn_edgeSet K hK
            ((dualGraph 2 K).mem_edgeSet.mpr hdual) ((dualGraph 2 K).mem_edgeSet.mpr hst.1)
            hshared
          rw [← Ts.mem_edgeSet, ← heq, Ts.mem_edgeSet]
          exact hrr'
        · exact hnotT hfT
      have hfne : (r.1 ∩ r'.1).Nonempty := K.nonempty_of_mem_faces hf.1
      set z := (r.1 ∩ r'.1).centroid ℝ id
      have hz : z ∈ openSimplex (r.1 ∩ r'.1) := centroid_mem_openSimplex hfne
      have hzF : z ∈ F := hopenF _ hf.1 hfG hz
      have hS₁ := hjoin z (hclosure (K.nonempty_of_mem_faces r.2.1) Finset.inter_subset_left hz)
      have hS₂ := hjoin z (hclosure (K.nonempty_of_mem_faces r'.2.1) Finset.inter_subset_right hz)
      have hS := hS₁.union z (Or.inr rfl) (Or.inr rfl) hS₂
      have hSF : (openSimplex r.1 ∪ {z}) ∪ (openSimplex r'.1 ∪ {z}) ⊆ F :=
        union_subset (union_subset (hopenF _ r.2.1 (htriG r)) (singleton_subset_iff.mpr hzF))
          (union_subset (hopenF _ r'.2.1 (htriG r')) (singleton_subset_iff.mpr hzF))
      have hy' := centroid_mem_openSimplex (K.nonempty_of_mem_faces r'.2.1)
      have hsub := hS.subset_connectedComponentIn (Or.inr (Or.inl hy')) hSF
      rw [← connectedComponentIn_eq (ih hx₀ hy')] at hsub
      exact fun x hx => hsub (Or.inl (Or.inl hx))
  have hall : F ⊆ connectedComponentIn F x₀ := by
    intro y hy
    obtain ⟨σ, hσ, hyσ⟩ := exists_face_mem_openSimplex K hy.1
    have hσG : σ ∉ G.faces := fun h =>
      hy.2 (G.convexHull_subset_space h (openSimplex_subset_convexHull σ hyσ))
    obtain ⟨τ, hτ, hστ, hτcard⟩ :=
      hK.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq hσ
    let r : {s : Finset E // s ∈ K.faces ∧ s.card = 3} := ⟨τ, hτ, hτcard⟩
    have hS := hjoin y (hclosure (K.nonempty_of_mem_faces hτ) hστ hyσ)
    have hSF : openSimplex τ ∪ {y} ⊆ F :=
      union_subset (hopenF τ hτ (htriG r)) (singleton_subset_iff.mpr hy)
    have hy' := centroid_mem_openSimplex (K.nonempty_of_mem_faces hτ)
    have hsub := hS.subset_connectedComponentIn (Or.inl hy') hSF
    rw [← connectedComponentIn_eq (htri r hy')] at hsub
    exact hsub (Or.inr rfl)
  rw [← Subset.antisymm (connectedComponentIn_subset F x₀) hall]
  exact isPreconnected_connectedComponentIn

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifold.exists_nonseparating_circle_subcomplex
