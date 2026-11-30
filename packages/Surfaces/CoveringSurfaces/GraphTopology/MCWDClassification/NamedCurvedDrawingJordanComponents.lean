module
public import MCWDClassification.NamedEdgeCurvedJordanCycle
public import Schoenflies.Graph.Component
@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}

/-- Restrict the original curved drawing to a graph component. -/
theorem IsDrawing.induce_component (hd : G.IsDrawing d) (u : Plane) :
    (G.induce (G.component u)).IsDrawing d := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨x,y,hl⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet he
    have hp := hd.edge_param hl.1.edge_mem
    refine ⟨hp.1,hp.2.1,hp.2.2,?_,?_⟩
    · rcases hp.2.2.left_eq_or_eq hl.1 with h | h
      · exact h.symm ▸ hl.2.1
      · exact h.symm ▸ hl.2.2
    · rcases hp.2.2.right_eq_or_eq hl.1 with h | h <;> rw [h] <;> first | exact hl.2.1 | exact hl.2.2
  · intro e x y v hl hv hve
    exact hd.vertex_mem_edgeArc hl.1 (G.component_subset_vertexSet hv) hve
  · intro e f he hf hne p hpe hpf
    obtain ⟨x,y,he'⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet he
    obtain ⟨v,w,hf'⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet hf
    have hp := hd.edge_inter he'.1.edge_mem hf'.1.edge_mem hne hpe hpf
    have hpend := hd.vertex_mem_edgeArc he'.1 hp.1 hpe
    have hpc : p ∈ G.component u := hpend.elim (fun h => h ▸ he'.2.1) (fun h => h ▸ he'.2.2)
    refine ⟨hpc,?_,?_⟩
    · obtain ⟨q,hq⟩ := hp.2.1
      exact ⟨q,hq,hpc,G.mem_component_of_isLink hpc hq⟩
    · obtain ⟨q,hq⟩ := hp.2.2
      exact ⟨q,hq,hpc,G.mem_component_of_isLink hpc hq⟩

/-- Inducing on a component does not change the degrees of its vertices. -/
theorem degree_induce_component (u : Plane) {x : Plane} (hx : x ∈ G.component u) :
    (G.induce (G.component u)).degree x = G.degree x := by
  have hi : (G.induce (G.component u)).incidenceSet x = G.incidenceSet x := by
    ext e
    constructor
    · rintro ⟨y,hl⟩; exact ⟨y,hl.1⟩
    · rintro ⟨y,hl⟩; exact ⟨y,hl,hx,G.mem_component_of_isLink hx hl⟩
  have hl : (G.induce (G.component u)).loopSet x = G.loopSet x := by
    ext e
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h,hx,hx⟩
  simp only [Graph.degree_def,hi,hl]

/-- An original vertex on the drawn component belongs to that component. -/
theorem IsDrawing.vertex_mem_component_of_mem_pointSet_induce (hd : G.IsDrawing d)
    {u x : Plane} (hx : x ∈ V(G))
    (hp : x ∈ pointSet (G.induce (G.component u)) d) : x ∈ G.component u := by
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hp
    obtain ⟨a,b,hl⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet he
    rcases hd.vertex_mem_edgeArc hl.1 hx hxe with rfl | rfl
    · exact hl.2.1
    · exact hl.2.2

/-- Different graph components have disjoint actual curved carriers. -/
theorem IsDrawing.pointSet_induce_component_eq_or_disjoint (hd : G.IsDrawing d)
    (u v : Plane) : pointSet (G.induce (G.component u)) d = pointSet (G.induce (G.component v)) d ∨
      Disjoint (pointSet (G.induce (G.component u)) d) (pointSet (G.induce (G.component v)) d) := by
  rcases G.component_eq_or_disjoint u v with heq | hdis
  · exact Or.inl (by rw [heq])
  right
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  by_cases hx : x ∈ V(G)
  · exact Set.disjoint_left.mp hdis
      (hd.vertex_mem_component_of_mem_pointSet_induce hx hxu)
      (hd.vertex_mem_component_of_mem_pointSet_induce hx hxv)
  have hex {w : Plane} (h : x ∈ pointSet (G.induce (G.component w)) d) :
      ∃ e, e ∈ E(G.induce (G.component w)) ∧ x ∈ edgeArc d e := by
    rcases h with h | h
    · exact False.elim (hx (G.component_subset_vertexSet h))
    · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp h
      exact ⟨e,he,hxe⟩
  obtain ⟨e,he,hxe⟩ := hex hxu
  obtain ⟨f,hf,hxf⟩ := hex hxv
  obtain ⟨a,b,he'⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet he
  obtain ⟨c,j,hf'⟩ := (G.induce (G.component v)).exists_isLink_of_mem_edgeSet hf
  have hef := hd.unique_edge_at he'.1.edge_mem hf'.1.edge_mem hx hxe hxf
  subst f
  rcases he'.1.left_eq_or_eq hf'.1 with hac | haj
  · exact Set.disjoint_left.mp hdis he'.2.1 (hac.symm ▸ hf'.2.1)
  · exact Set.disjoint_left.mp hdis he'.2.1 (haj.symm ▸ hf'.2.2)

/-- The actual component carriers cover the whole original drawing. -/
theorem pointSet_eq_iUnion_component (G : Graph Plane β) (d : β → ℝ → Plane) :
    pointSet G d = ⋃ u ∈ V(G), pointSet (G.induce (G.component u)) d := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact mem_iUnion₂.mpr ⟨x,hx,Or.inl (G.mem_component_self hx)⟩
    · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
      obtain ⟨a,b,hl⟩ := G.exists_isLink_of_mem_edgeSet he
      have hca := G.mem_component_self hl.left_mem
      have hcb := G.mem_component_of_isLink hca hl
      exact mem_iUnion₂.mpr ⟨a,hl.left_mem,Graph.edgeArc_subset_pointSet (G := G.induce (G.component a))
        (drawing := d) ((G.induce (G.component a)).edge_mem_iff_exists_isLink e |>.mpr ⟨a,b,hl,hca,hcb⟩) hxe⟩
  · intro x hx
    obtain ⟨u,_,hxu⟩ := mem_iUnion₂.mp hx
    rcases hxu with hxu | hxu
    · exact Or.inl (G.component_subset_vertexSet hxu)
    · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hxu
      exact Graph.edgeArc_subset_pointSet (G := G) (drawing := d) (G.induce_component_le.edgeSet_mono he) hxe

/-- A finite degree-two actual curved drawing is a finite disjoint family
of Jordan curves, with exact original carrier and parallel cycles retained. -/
theorem IsDrawing.exists_disjoint_jordan_family_of_degree_two [G.Finite]
    (hd : G.IsDrawing d) (hdegree : ∀ x ∈ V(G), G.degree x = 2) :
    ∃ J : Finset (Set Plane), (⋃ C ∈ J, C) = pointSet G d ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  classical
  let J := G.vertexFinset.image (fun u => pointSet (G.induce (G.component u)) d)
  refine ⟨J,?_,?_,?_⟩
  · rw [pointSet_eq_iUnion_component]
    ext x
    simp only [J,Finset.mem_image,Graph.mem_vertexFinset,mem_iUnion,exists_prop]
    aesop
  · intro C hC
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hC
    have hu' : u ∈ V(G) := Graph.mem_vertexFinset.mp hu
    have := Graph.Finite.of_le (G.induce_component_le (u := u))
    exact (hd.induce_component u).tauCeti_isJordanCurve_pointSet_of_connected_degree_two
      (G.induce_component_connected hu') (fun x hx => (G.degree_induce_component u hx).trans (hdegree x (G.component_subset_vertexSet hx)))
  · intro C hC D hD hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hD
    exact (hd.pointSet_induce_component_eq_or_disjoint u v).resolve_left hne
end Graph

