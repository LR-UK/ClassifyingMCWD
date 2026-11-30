module
public import MCWDClassification.FullNamedDrawingRealization
public import MCWDClassification.RegularJordanPreimageComponents

@[expose] public section
noncomputable section
open Set Schoenflies unitInterval
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane}

/-- Each ACTUAL induced graph-component carrier is a genuine arc or Jordan
curve, by existing path/cycle drawing realization. The original d and
carrier are unchanged. -/
theorem IsDrawing.component_pointSet_isArc_or_isJordanCurve [G.Finite]
    (hd : G.IsDrawing d) (hpos : ∀ x ∈ V(G),0 < G.degree x)
    (hmax : ∀ x ∈ V(G),G.degree x ≤ 2) {u : Plane} (hu : u ∈ V(G)) :
    (∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween (pointSet (G.induce (G.component u)) d) p q) ∨
      Schoenflies.IsJordanCurve (pointSet (G.induce (G.component u)) d) := by
  obtain ⟨_,_,_,hclass⟩ := component_path_or_cycle_of_positive_degree_le_two hpos hmax u hu
  have hdraw := hd.induce_component u
  rcases hclass with ⟨p,q,L,hpq,hpath⟩ | ⟨e,p,q,D,hcycle,hverts,hedges⟩
  · exact Or.inl ⟨p,q,hpq,hdraw.isArcBetween_pointSet_of_full_path hpath hpq⟩
  · exact Or.inr (hdraw.isJordanCurve_pointSet_of_exhaustive_cycle hcycle hverts hedges)

/-- A finite positive maximum-degree-two drawing is an ACTUAL finite
disjoint family of arcs/Jordan curves, and these sets are EXACTLY its
topological connected components. Finite closed-family separation is
reused; component equality is a conclusion, not a hypothesis. No cycles
are excluded and no dual graph/Euler identity is asserted. -/
theorem IsDrawing.exists_finite_arc_jordan_topological_components [G.Finite]
    (hd : G.IsDrawing d) (hpos : ∀ x ∈ V(G),0 < G.degree x)
    (hmax : ∀ x ∈ V(G),G.degree x ≤ 2) :
    ∃ T : Finset (Set Plane),(⋃ C ∈ T,C) = pointSet G d ∧
      (∀ C ∈ T,(∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween C p q) ∨ Schoenflies.IsJordanCurve C) ∧
      (∀ C ∈ T,∀ D ∈ T,C ≠ D → Disjoint C D) ∧
      (∀ C ∈ T,∀ x ∈ C,connectedComponentIn (pointSet G d) x = C) ∧
      ∀ u ∈ V(G),∀ x ∈ pointSet (G.induce (G.component u)) d,
        connectedComponentIn (pointSet G d) x = pointSet (G.induce (G.component u)) d := by
  classical
  let T := G.vertexFinset.image (fun u => pointSet (G.induce (G.component u)) d)
  have hcover : (⋃ C ∈ T,C) = pointSet G d := by
    rw [pointSet_eq_iUnion_component]
    ext x
    simp only [T,Finset.mem_image,Graph.mem_vertexFinset,mem_iUnion,exists_prop]
    aesop
  have hgeom : ∀ C ∈ T,(∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween C p q) ∨ Schoenflies.IsJordanCurve C := by
    intro C hC
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hC
    exact hd.component_pointSet_isArc_or_isJordanCurve hpos hmax (Graph.mem_vertexFinset.mp hu)
  have hpair : ∀ C ∈ T,∀ D ∈ T,C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hD
    exact (hd.pointSet_induce_component_eq_or_disjoint u v).resolve_left hne
  have hclosed : ∀ C ∈ T,IsClosed C := by
    intro C hC
    rcases hgeom C hC with ⟨p,q,_,ha⟩ | hj
    · exact ha.isArc.isClosed
    · exact hj.isClosed
  have hpre : ∀ C ∈ T,IsPreconnected C := by
    intro C hC
    rcases hgeom C hC with ⟨p,q,_,ha⟩ | hj
    · exact ha.isArc.isConnected.isPreconnected
    · exact hj.isConnected.isPreconnected
  have hcomponent : ∀ C ∈ T,∀ x ∈ C,connectedComponentIn (pointSet G d) x = C := by
    intro C hC x hx
    rw [←hcover]
    exact MCWDClassification.connectedComponentIn_finite_disjoint_closed_family
      T hclosed hpre hpair hC hx
  refine ⟨T,hcover,hgeom,hpair,hcomponent,?_⟩
  intro u hu x hx
  exact hcomponent _ (Finset.mem_image.mpr ⟨u,Graph.mem_vertexFinset.mpr hu,rfl⟩) x hx

end Graph
