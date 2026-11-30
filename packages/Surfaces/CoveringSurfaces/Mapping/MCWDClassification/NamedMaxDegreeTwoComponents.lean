module
public import MCWDClassification.NamedCurvedDrawingJordanComponents
public import MCWDClassification.NamedMaxDegreeTwoClassification

@[expose] public section
noncomputable section
open Set Schoenflies
open scoped Graph
namespace Graph
variable {β : Type*} {G : Graph Plane β}

/-- ACTUAL induced graph components inherit their ORIGINAL degrees by the
existing degree_induce_component theorem. Positive degree excludes the
edgeless singleton, leaving a full nontrivial path or exhaustive named
cycle. This is graph-component classification only; it does not identify
a topological component of the drawn point set. -/
theorem component_path_or_cycle_of_positive_degree_le_two [G.Finite]
    (hpos : ∀ x ∈ V(G),0 < G.degree x) (hmax : ∀ x ∈ V(G),G.degree x ≤ 2)
    (u : Plane) (hu : u ∈ V(G)) :
    let H := G.induce (G.component u)
    H.Finite ∧ H.Connected ∧
      (∀ x ∈ V(H),H.degree x = G.degree x) ∧
      ((∃ a b P,a ≠ b ∧ H.IsPathGraph a P b) ∨
        ∃ e a b D,H.IsCycleThrough e a b D ∧
          V(H) = H.walkVertices a D ∧ E(H) = {f | f ∈ e :: D}) := by
  let H := G.induce (G.component u)
  have hfin : H.Finite := Graph.Finite.of_le (G.induce_component_le (u := u))
  let : H.Finite := hfin
  have hconn : H.Connected := G.induce_component_connected hu
  have hdegree : ∀ x ∈ V(H),H.degree x = G.degree x :=
    fun x hx => G.degree_induce_component u hx
  have hmaxH : ∀ x ∈ V(H),H.degree x ≤ 2 := by
    intro x hx
    rw [hdegree x hx]
    exact hmax x (G.component_subset_vertexSet hx)
  have hposH : ∀ x ∈ V(H),0 < H.degree x := by
    intro x hx
    rw [hdegree x hx]
    exact hpos x (G.component_subset_vertexSet hx)
  have hclass := exists_singleton_or_path_or_cycle_of_connected_degree_le_two hconn hmaxH
  refine ⟨hfin,hconn,hdegree,?_⟩
  rcases hclass with ⟨a,hV,hE⟩ | hpath | hcycle
  · have ha : a ∈ V(H) := hV.symm ▸ mem_singleton a
    have hz : H.degree a = 0 := H.degree_eq_zero_iff.mpr (by
      intro e he
      have hem := he.edge_mem
      rw [hE] at hem
      exact hem)
    have hp := hposH a ha
    omega
  · exact Or.inl hpath
  · exact Or.inr hcycle

/-- A component of an ACTUAL loopless positive maximum-degree-two graph
is a full nontrivial path or a full NONLOOP named cycle. Parallel two-edge
cycles are preserved. In the actual meromorphic application looplessness
is already proved from the injective unit arcs, not a new geometric input. -/
theorem component_path_or_nonloop_cycle_of_positive_degree_le_two [G.Finite]
    (hpos : ∀ x ∈ V(G),0 < G.degree x) (hmax : ∀ x ∈ V(G),G.degree x ≤ 2)
    (hloop : ∀ e x,¬ G.IsLoopAt e x) (u : Plane) (hu : u ∈ V(G)) :
    let H := G.induce (G.component u)
    H.Finite ∧ H.Connected ∧
      (∀ x ∈ V(H),H.degree x = G.degree x) ∧
      ((∃ a b P,a ≠ b ∧ H.IsPathGraph a P b) ∨
        ∃ e a b D,a ≠ b ∧ H.IsCycleThrough e a b D ∧
          V(H) = H.walkVertices a D ∧ E(H) = {f | f ∈ e :: D}) := by
  obtain ⟨hfin,hconn,hdegree,hclass⟩ := component_path_or_cycle_of_positive_degree_le_two hpos hmax u hu
  refine ⟨hfin,hconn,hdegree,?_⟩
  rcases hclass with hpath | ⟨e,a,b,D,hcycle,hverts,hedges⟩
  · exact Or.inl hpath
  · have hab : a ≠ b := by
      intro hab
      subst b
      exact hloop e a hcycle.isLink.1
    exact Or.inr ⟨e,a,b,D,hab,hcycle,hverts,hedges⟩

end Graph
