module
public import Schoenflies.Graph.Tree

@[expose] public section
noncomputable section
open Set
open scoped Graph

namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- A finite connected named-edge graph of degree two has a cycle.
This uses the existing finite-tree leaf theorem and retains parallel edges. -/
theorem exists_cycleThrough_of_connected_degree_two [G.Finite]
    (hconn : G.Connected) (hdeg : ∀ x ∈ V(G), G.degree x = 2) :
    ∃ e u v D, G.IsCycleThrough e u v D := by
  classical
  by_contra hnone
  have hac : G.IsAcyclic := by
    intro e _ hc
    obtain ⟨u, v, D, hc⟩ := hc
    exact hnone ⟨e, u, v, D, hc⟩
  obtain ⟨u, hu⟩ := hconn.nonempty
  have hex : ∃ e, G.Inc e u := by
    by_contra hn
    have hz : G.degree u = 0 := G.degree_eq_zero_iff.mpr (by simpa using hn)
    rw [hdeg u hu] at hz
    omega
  obtain ⟨e, v, hl⟩ := hex
  have huv : u ≠ v := by
    intro h
    subst v
    exact hac.not_isLoopAt e u hl
  have hcard : 2 ≤ V(G).ncard := by
    have hs : ({u, v} : Set α) ⊆ V(G) := by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, hl.right_mem⟩
    simpa [huv] using Set.ncard_le_ncard hs (G.finite_vertexSet)
  obtain ⟨x, hx⟩ := (show G.IsTree from ⟨hconn, hac⟩).has_leaf hcard
  have := hdeg x hx.mem_vertexSet
  rw [hx.degree_eq_one] at this
  omega

/-- At each vertex of a non-loop named-edge cycle, two distinct cycle
edges are incident. The detour path may consist of a single parallel edge. -/
theorem IsCycleThrough.exists_two_incident_edges
    {e : β} {u v x : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (huv : u ≠ v)
    (hx : x ∈ G.walkVertices u D) :
    ∃ a b, a ≠ b ∧ a ∈ e :: D ∧ b ∈ e :: D ∧ G.Inc a x ∧ G.Inc b x := by
  classical
  by_cases hxu : x = u
  · subst x
    obtain ⟨b, hb, hbi⟩ := hc.isPath.isWalk.exists_inc_source (hc.isPath.ne_nil huv)
    exact ⟨e, b, fun h => hc.notMem (h ▸ hb), List.mem_cons_self,
      List.mem_cons_of_mem _ hb, hc.isLink.inc_left, hbi⟩
  by_cases hxv : x = v
  · subst x
    obtain ⟨b, hb, hbi⟩ := hc.isPath.reverse.isWalk.exists_inc_source
      (hc.isPath.reverse.ne_nil huv.symm)
    have hbD : b ∈ D := List.mem_reverse.mp hb
    exact ⟨e, b, fun h => hc.notMem (h ▸ hbD), List.mem_cons_self,
      List.mem_cons_of_mem _ hbD, hc.isLink.inc_right, hbi⟩
  obtain ⟨A, B, hD, hA, hB, _⟩ := hc.isPath.split hx
  obtain ⟨a, ha, hai⟩ := hA.reverse.isWalk.exists_inc_source (hA.reverse.ne_nil hxu)
  obtain ⟨b, hb, hbi⟩ := hB.isWalk.exists_inc_source (hB.ne_nil hxv)
  have haA : a ∈ A := List.mem_reverse.mp ha
  have hdis : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := (List.nodup_append.mp (hD ▸ hc.isPath.nodup)).2.2
  refine ⟨a, b, ?_, List.mem_cons_of_mem _ ?_, List.mem_cons_of_mem _ ?_, hai, hbi⟩
  · intro hab
    exact hdis a haA b hb hab
  · rw [hD]; exact List.mem_append_left _ haA
  · rw [hD]; exact List.mem_append_right _ hb

/-- Degree two leaves no additional edge incident at a cycle vertex. -/
theorem IsCycleThrough.incident_mem_of_degree_two [G.Finite]
    {e a : β} {u v x : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (huv : u ≠ v)
    (hdeg : ∀ z ∈ V(G), G.degree z = 2)
    (hx : x ∈ G.walkVertices u D) (ha : G.Inc a x) : a ∈ e :: D := by
  classical
  obtain ⟨b, c, hbc, hb, hc', hbi, hci⟩ := hc.exists_two_incident_edges huv hx
  have hs : ({b, c} : Set β) ⊆ G.incidenceSet x := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hbi, hci⟩
  have hcard : (G.incidenceSet x).ncard ≤ ({b, c} : Set β).ncard := by
    simpa [hbc, hdeg x ha.vertex_mem] using G.ncard_incidenceSet_le_degree x
  have heq := Set.eq_of_subset_of_ncard_le hs hcard (G.finite_incidenceSet x)
  have ham : a ∈ ({b, c} : Set β) := heq.symm ▸ ha
  rcases ham with rfl | ham
  · exact hb
  · exact (Set.mem_singleton_iff.mp ham) ▸ hc'

/-- In a connected degree-two named-edge graph a non-loop cycle contains
every vertex and edge. No simplicity or no-parallel-edge hypothesis occurs. -/
theorem IsCycleThrough.exhausts_of_connected_degree_two [G.Finite]
    {e : β} {u v : α} {D : List β}
    (hc : G.IsCycleThrough e u v D) (huv : u ≠ v)
    (hconn : G.Connected) (hdeg : ∀ z ∈ V(G), G.degree z = 2) :
    G.walkVertices u D = V(G) ∧ ∀ a ∈ E(G), a ∈ e :: D := by
  have hclosed : ∀ {a x y}, x ∈ G.walkVertices u D → G.IsLink a x y →
      y ∈ G.walkVertices u D := by
    intro a x y hx hl
    have ha := hc.incident_mem_of_degree_two huv hdeg hx hl.inc_left
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases hl.inc_right.eq_or_eq_of_isLink hc.isLink with rfl | rfl
      · exact G.mem_walkVertices_self
      · exact hc.isPath.target_mem_walkVertices
    · exact G.mem_walkVertices_of_mem_covered ⟨a, ha, hl.inc_right⟩
  have hreach : ∀ {x y W}, G.IsWalk x W y → x ∈ G.walkVertices u D →
      y ∈ G.walkVertices u D := by
    intro x y W hW
    induction hW with
    | nil _ => exact id
    | cons hl _ ih => exact fun hx => ih (hclosed hx hl)
  have hverts : G.walkVertices u D = V(G) := by
    apply Set.Subset.antisymm hc.isPath.isWalk.walkVertices_subset
    intro x hx
    obtain ⟨W, hW⟩ := hconn.reaches hc.isLink.left_mem hx
    exact hreach hW G.mem_walkVertices_self
  refine ⟨hverts, ?_⟩
  intro a ha
  obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet ha
  exact hc.incident_mem_of_degree_two huv hdeg (hverts.symm ▸ hl.left_mem) hl.inc_left

end Graph

