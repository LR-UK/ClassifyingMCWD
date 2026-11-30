module
public import MCWDClassification.NamedMaxDegreeTwoSaturation

@[expose] public section
noncomputable section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- At most two edge ends leave no unused incident name at a cycle vertex.
The loop case is retained as a one-edge cycle; parallel two-edge cycles
are retained by the existing named path/cycle definitions. -/
theorem IsCycleThrough.incident_mem_of_degree_le_two [G.Finite]
    {e a : β} {u v x : α} {D : List β} (hc : G.IsCycleThrough e u v D)
    (hdeg : ∀ z ∈ V(G),G.degree z ≤ 2)
    (hx : x ∈ G.walkVertices u D) (ha : G.Inc a x) : a ∈ e :: D := by
  by_cases huv : u = v
  · subst v
    have hD : D = [] := hc.isPath.eq_nil_of_endpoints_eq rfl
    have hxu : x = u := by simpa only [hD,walkVertices_nil,mem_singleton_iff] using hx
    subst x
    have he : a = e :=
      (show G.IsLoopAt e u from hc.isLink).incident_eq_of_degree_le_two
        (hdeg u hc.isLink.left_mem) ha
    exact he ▸ List.mem_cons_self
  · obtain ⟨b,c,hbc,hb,hc',hbi,hci⟩ := hc.exists_two_incident_edges huv hx
    rcases incident_eq_or_eq_of_two_incident_edges_degree_le_two
      (hdeg x ha.vertex_mem) hbc hbi hci ha with rfl | rfl
    · exact hb
    · exact hc'

/-- In a connected finite named multigraph of maximum degree two, an
ACTUAL cycle exhausts every vertex and named edge. Includes isolated
loops and cycles consisting of two parallel named edges. -/
theorem IsCycleThrough.exhausts_of_connected_degree_le_two [G.Finite]
    {e : β} {u v : α} {D : List β} (hc : G.IsCycleThrough e u v D)
    (hconn : G.Connected) (hdeg : ∀ z ∈ V(G),G.degree z ≤ 2) :
    G.walkVertices u D = V(G) ∧ E(G) = {a | a ∈ e :: D} := by
  have hclosed : ∀ {a x y},x ∈ G.walkVertices u D → G.IsLink a x y →
      y ∈ G.walkVertices u D := by
    intro a x y hx hl
    have ha := hc.incident_mem_of_degree_le_two hdeg hx hl.inc_left
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases hl.inc_right.eq_or_eq_of_isLink hc.isLink with rfl | rfl
      · exact G.mem_walkVertices_self
      · exact hc.isPath.target_mem_walkVertices
    · exact G.mem_walkVertices_of_mem_covered ⟨a,ha,hl.inc_right⟩
  have hreach : ∀ {x y W},G.IsWalk x W y → x ∈ G.walkVertices u D →
      y ∈ G.walkVertices u D := by
    intro x y W hW
    induction hW with
    | nil _ => exact id
    | cons hl _ ih => exact fun hx => ih (hclosed hx hl)
  have hverts : G.walkVertices u D = V(G) := by
    apply Subset.antisymm hc.isPath.isWalk.walkVertices_subset
    intro x hx
    obtain ⟨W,hW⟩ := hconn.reaches hc.isLink.left_mem hx
    exact hreach hW G.mem_walkVertices_self
  refine ⟨hverts,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨x,y,hl⟩ := G.exists_isLink_of_mem_edgeSet ha
    exact hc.incident_mem_of_degree_le_two hdeg (hverts.symm ▸ hl.left_mem) hl.inc_left
  · intro ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc.isLink.edge_mem
    · exact hc.isPath.edge_mem ha

end Graph
