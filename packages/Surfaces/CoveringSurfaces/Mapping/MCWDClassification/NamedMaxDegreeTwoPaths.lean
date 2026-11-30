module
public import MCWDClassification.NamedMaxDegreeTwoSaturation

@[expose] public section
noncomputable section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- In an acyclic maximum-degree-two graph, every edge incident at a vertex
of an ACTUAL longest path belongs to that path. Existing longest-path
endpoint control handles the ends; two distinct internal path edges
saturate every internal vertex. -/
theorem IsAcyclic.longest_path_incident_mem_of_degree_le_two [G.Finite]
    (hac : G.IsAcyclic) (hdeg : ∀ x ∈ V(G),G.degree x ≤ 2)
    {u v x : α} {P : List β} (hP : G.IsPath u P v)
    (hlong : ∀ x' y' (Q : List β),G.IsPath x' Q y' → Q.length ≤ P.length)
    {a : β} (hx : x ∈ G.walkVertices u P) (ha : G.Inc a x) : a ∈ P := by
  by_cases hxu : x = u
  · subst x;exact hac.longest_path_source_edge hP hlong ha
  by_cases hxv : x = v
  · subst x
    have hrev : ∀ x' y' (Q : List β),G.IsPath x' Q y' → Q.length ≤ P.reverse.length := by
      intro x' y' Q hQ
      rw [List.length_reverse]
      exact hlong x' y' Q hQ
    exact List.mem_reverse.mp (hac.longest_path_source_edge hP.reverse hrev ha)
  obtain ⟨b,c,hbc,hb,hc,hbi,hci⟩ := hP.exists_two_incident_edges_at_internal_vertex hx hxu hxv
  rcases incident_eq_or_eq_of_two_incident_edges_degree_le_two
    (hdeg x ha.vertex_mem) hbc hbi hci ha with rfl | rfl
  · exact hb
  · exact hc

/-- A longest path exhausts the ACTUAL connected acyclic maximum-degree-two
named graph. The existing IsPathGraph certificate retains every original
vertex, edge name and its path order, including an edgeless singleton. -/
theorem IsAcyclic.longest_path_is_spanning_of_degree_le_two [G.Finite]
    (hac : G.IsAcyclic) (hconn : G.Connected) (hdeg : ∀ x ∈ V(G),G.degree x ≤ 2)
    {u v : α} {P : List β} (hP : G.IsPath u P v)
    (hlong : ∀ x' y' (Q : List β),G.IsPath x' Q y' → Q.length ≤ P.length) :
    G.IsPathGraph u P v := by
  have hclosed : ∀ {a x y},x ∈ G.walkVertices u P → G.IsLink a x y →
      y ∈ G.walkVertices u P := by
    intro a x y hx hl
    have ha := hac.longest_path_incident_mem_of_degree_le_two hdeg hP hlong hx hl.inc_left
    exact G.mem_walkVertices_of_mem_covered ⟨a,ha,hl.inc_right⟩
  have hreach : ∀ {x y W},G.IsWalk x W y → x ∈ G.walkVertices u P →
      y ∈ G.walkVertices u P := by
    intro x y W hW
    induction hW with
    | nil _ => exact id
    | cons hl _ ih => exact fun hx => ih (hclosed hx hl)
  have hverts : V(G) = G.walkVertices u P := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨W,hW⟩ := hconn.reaches hP.left_mem hx
      exact hreach hW G.mem_walkVertices_self
    · exact hP.isWalk.walkVertices_subset
  have hedges : E(G) = {a | a ∈ P} := by
    ext a
    constructor
    · intro ha
      obtain ⟨x,y,hl⟩ := G.exists_isLink_of_mem_edgeSet ha
      exact hac.longest_path_incident_mem_of_degree_le_two hdeg hP hlong
        (hverts ▸ hl.left_mem) hl.inc_left
    · exact hP.edge_mem
  exact ⟨hP,hedges,hverts⟩

end Graph
