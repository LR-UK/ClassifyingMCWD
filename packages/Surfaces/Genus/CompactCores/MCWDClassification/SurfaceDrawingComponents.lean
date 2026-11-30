module
public import MCWDClassification.SurfaceDrawingCycles
public import Schoenflies.Graph.Component

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set unitInterval Graph
open scoped Graph
namespace MCWDClassification
variable {X β : Type*} [TopologicalSpace X]
    {G : Graph X β} {d : β → ℝ → X}

/-- The original named-edge cycle exhausts a connected degree-two carrier,
without replacing any of its actual drawn arcs. -/
theorem SurfaceArcDrawing.cycle_carrier_eq [G.Finite]
    (hd : SurfaceArcDrawing G d) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2)
    {e : β} {u v : X} {D : List β} (hc : G.IsCycleThrough e u v D) :
    surfaceEdgesCover d (e :: D) = surfaceDrawingCarrier G d := by
  have huv := hd.link_endpoints_ne hc.isLink
  obtain ⟨hverts,hedges⟩ := hc.exhausts_of_connected_degree_two huv hconn hdeg
  apply Set.Subset.antisymm
  · apply surfaceEdgesCover_subset_surfaceDrawingCarrier
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc.isLink.edge_mem
    · exact hc.isPath.isWalk.edge_mem ha
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨a,_,_,ha,_,hai,_⟩ := hc.exists_two_incident_edges huv (hverts.symm ▸ hx)
      obtain ⟨y,hl⟩ := hai
      exact mem_surfaceEdgesCover ha (hd.edge_isArcBetween hl).left_mem
    · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
      exact mem_surfaceEdgesCover (hedges a ha) hxa

/-- A finite connected degree-two drawing in a Hausdorff space occupies
an actual Jordan curve, in the existing Tau Ceti sense. -/
theorem SurfaceArcDrawing.isJordanCurve_carrier_of_connected_degree_two
    [T2Space X] [G.Finite] (hd : SurfaceArcDrawing G d) (hconn : G.Connected)
    (hdeg : ∀ x ∈ V(G), G.degree x = 2) :
    TauCeti.IsJordanCurve (surfaceDrawingCarrier G d) := by
  obtain ⟨e,u,v,D,hc⟩ := Graph.exists_cycleThrough_of_connected_degree_two hconn hdeg
  exact hd.cycle_carrier_eq hconn hdeg hc ▸ hd.cycle_isJordanCurve hc

/- The following component bookkeeping generalizes the existing
NamedCurvedDrawingJordanComponents.lean, preserving its actual carriers. -/
/-- Restrict the original curved drawing to a graph component. -/
theorem SurfaceArcDrawing.induce_component (hd : SurfaceArcDrawing G d) (u : X) :
    SurfaceArcDrawing (G.induce (G.component u)) d := by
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

omit [TopologicalSpace X] in
/-- Inducing on a component does not change the degrees of its vertices. -/
theorem degree_induce_component (u : X) {x : X} (hx : x ∈ G.component u) :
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
theorem SurfaceArcDrawing.vertex_mem_component_of_mem_surfaceDrawingCarrier_induce (hd : SurfaceArcDrawing G d)
    {u x : X} (hx : x ∈ V(G))
    (hp : x ∈ surfaceDrawingCarrier (G.induce (G.component u)) d) : x ∈ G.component u := by
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hp
    obtain ⟨a,b,hl⟩ := (G.induce (G.component u)).exists_isLink_of_mem_edgeSet he
    rcases hd.vertex_mem_edgeArc hl.1 hx hxe with rfl | rfl
    · exact hl.2.1
    · exact hl.2.2

/-- Different graph components have disjoint actual curved carriers. -/
theorem SurfaceArcDrawing.surfaceDrawingCarrier_induce_component_eq_or_disjoint (hd : SurfaceArcDrawing G d)
    (u v : X) : surfaceDrawingCarrier (G.induce (G.component u)) d = surfaceDrawingCarrier (G.induce (G.component v)) d ∨
      Disjoint (surfaceDrawingCarrier (G.induce (G.component u)) d) (surfaceDrawingCarrier (G.induce (G.component v)) d) := by
  rcases G.component_eq_or_disjoint u v with heq | hdis
  · exact Or.inl (by rw [heq])
  right
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  by_cases hx : x ∈ V(G)
  · exact Set.disjoint_left.mp hdis
      (hd.vertex_mem_component_of_mem_surfaceDrawingCarrier_induce hx hxu)
      (hd.vertex_mem_component_of_mem_surfaceDrawingCarrier_induce hx hxv)
  have hex {w : X} (h : x ∈ surfaceDrawingCarrier (G.induce (G.component w)) d) :
      ∃ e, e ∈ E(G.induce (G.component w)) ∧ x ∈ surfaceEdgeArc d e := by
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
theorem surfaceDrawingCarrier_eq_iUnion_component (G : Graph X β) (d : β → ℝ → X) :
    surfaceDrawingCarrier G d = ⋃ u ∈ V(G), surfaceDrawingCarrier (G.induce (G.component u)) d := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact mem_iUnion₂.mpr ⟨x,hx,Or.inl (G.mem_component_self hx)⟩
    · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
      obtain ⟨a,b,hl⟩ := G.exists_isLink_of_mem_edgeSet he
      have hca := G.mem_component_self hl.left_mem
      have hcb := G.mem_component_of_isLink hca hl
      exact mem_iUnion₂.mpr ⟨a,hl.left_mem,surfaceEdgeArc_subset_surfaceDrawingCarrier (G := G.induce (G.component a))
        (drawing := d) ((G.induce (G.component a)).edge_mem_iff_exists_isLink e |>.mpr ⟨a,b,hl,hca,hcb⟩) hxe⟩
  · intro x hx
    obtain ⟨u,_,hxu⟩ := mem_iUnion₂.mp hx
    rcases hxu with hxu | hxu
    · exact Or.inl (G.component_subset_vertexSet hxu)
    · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hxu
      exact surfaceEdgeArc_subset_surfaceDrawingCarrier (G := G) (drawing := d) (G.induce_component_le.edgeSet_mono he) hxe

/-- A finite degree-two actual curved drawing is a finite disjoint family
of Jordan curves, with exact original carrier and parallel cycles retained. -/
theorem SurfaceArcDrawing.exists_disjoint_jordan_family_of_degree_two [T2Space X] [G.Finite]
    (hd : SurfaceArcDrawing G d) (hdegree : ∀ x ∈ V(G), G.degree x = 2) :
    ∃ J : Finset (Set X), (⋃ C ∈ J, C) = surfaceDrawingCarrier G d ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  classical
  let J := G.vertexFinset.image (fun u => surfaceDrawingCarrier (G.induce (G.component u)) d)
  refine ⟨J,?_,?_,?_⟩
  · rw [surfaceDrawingCarrier_eq_iUnion_component]
    ext x
    simp only [J,Finset.mem_image,Graph.mem_vertexFinset,mem_iUnion,exists_prop]
    aesop
  · intro C hC
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hC
    have hu' : u ∈ V(G) := Graph.mem_vertexFinset.mp hu
    have := Graph.Finite.of_le (G.induce_component_le (u := u))
    exact (hd.induce_component u).isJordanCurve_carrier_of_connected_degree_two
      (G.induce_component_connected hu') (fun x hx => (degree_induce_component (G := G) u hx).trans (hdegree x (G.component_subset_vertexSet hx)))
  · intro C hC D hD hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hD
    exact (hd.surfaceDrawingCarrier_induce_component_eq_or_disjoint u v).resolve_left hne

#print axioms SurfaceArcDrawing.cycle_carrier_eq
#print axioms SurfaceArcDrawing.isJordanCurve_carrier_of_connected_degree_two
#print axioms SurfaceArcDrawing.induce_component
#print axioms degree_induce_component
#print axioms SurfaceArcDrawing.surfaceDrawingCarrier_induce_component_eq_or_disjoint
#print axioms surfaceDrawingCarrier_eq_iUnion_component
#print axioms SurfaceArcDrawing.exists_disjoint_jordan_family_of_degree_two
end MCWDClassification
