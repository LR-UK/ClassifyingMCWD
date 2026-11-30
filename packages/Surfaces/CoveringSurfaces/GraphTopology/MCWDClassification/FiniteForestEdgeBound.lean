module
public import MCWDClassification.AhlforsLeafDeletion

@[expose] public section
noncomputable section
open Set Function
open scoped Graph
namespace Graph

/-- A finite native FOREST with an actual edge has a leaf, without a
connectedness assumption. Reuse the longest-path leaf theorem on the SAME
graph; disconnected components and isolated vertices are preserved. -/
theorem IsAcyclic.exists_leaf_of_edge_nonempty
    {α β : Type*} {G : Graph α β} [G.Finite] (hac : G.IsAcyclic)
    (hE : E(G).Nonempty) : ∃ x,G.IsLeaf x := by
  obtain ⟨e,he⟩ := hE
  obtain ⟨u,v,hl⟩ := exists_isLink_of_mem_edgeSet he
  have huv : u ≠ v := by
    intro h
    subst v
    exact hac.not_isLoopAt e u hl
  obtain ⟨x,y,P,hP,hlong⟩ := exists_longest_path hl.left_mem
  have hlen := hlong u v [e] (.single hl huv)
  have hPne : P ≠ [] := by intro h;subst P;simp at hlen
  obtain ⟨g,_,hg⟩ := hP.isWalk.exists_inc_source hPne
  exact ⟨x,hac.longest_path_source_is_leaf hP hlong hg⟩

/-- EVERY nonempty finite native forest satisfies E+1≤V, including
DISCONNECTED graphs and isolated vertices. This is the base case needed
by actual curved planar weak Euler; no planar/drawing input is assumed. -/
theorem IsAcyclic.edge_count_add_one_le_vertices
    {α β : Type*} {G : Graph α β} [G.Finite] (hac : G.IsAcyclic)
    (hV : V(G).Nonempty) : E(G).ncard + 1 ≤ V(G).ncard := by
  classical
  suffices h : ∀ (n : ℕ) (H : Graph α β),H.Finite → V(H).ncard ≤ n →
      H.IsAcyclic → V(H).Nonempty → E(H).ncard + 1 ≤ V(H).ncard by
    exact h V(G).ncard G inferInstance le_rfl hac hV
  intro n
  induction n with
  | zero =>
    intro H hfin hn _ hv
    let : H.Finite := hfin
    have hp := (Set.ncard_pos (finite_vertexSet H)).mpr hv
    omega
  | succ n ih =>
    intro H hfin hn hac hv
    let : H.Finite := hfin
    by_cases hE : E(H).Nonempty
    · obtain ⟨x,hx⟩ := hac.exists_leaf_of_edge_nonempty hE
      let : (H.deleteVerts {x}).Finite := Finite.of_le deleteVerts_le
      obtain ⟨hvcount,hecount⟩ := MCWDClassification.ahlfors_delete_leaf_exact_counts H hx
      obtain ⟨e,y,hyx,hxy⟩ := hx.exists_isLink
      have hy : y ∈ V(H.deleteVerts {x}) := by
        rw [vertexSet_deleteVerts]
        exact ⟨hxy.right_mem,by simpa using hyx⟩
      have hh := ih (H.deleteVerts {x}) inferInstance (by omega) (hac.anti deleteVerts_le) ⟨y,hy⟩
      omega
    · have he : E(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      have hp := (Set.ncard_pos (finite_vertexSet H)).mpr hv
      rw [he]
      simp only [Set.ncard_empty,zero_add]
      omega

end Graph

