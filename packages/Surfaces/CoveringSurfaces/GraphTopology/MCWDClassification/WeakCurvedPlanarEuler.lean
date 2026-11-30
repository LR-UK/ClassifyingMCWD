module
public import MCWDClassification.CycleEdgeFaceCountIncrease
public import MCWDClassification.FiniteForestEdgeBound
public import Schoenflies.Graph.OuterFace

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Graph
namespace Graph

/-- Actual finite full-face family is nonempty: the existing unbounded
face theorem supplies a genuine exterior point of the SAME compact drawing. -/
theorem IsDrawing.full_face_count_pos
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane} [G.Finite]
    (hd : G.IsDrawing d) (hfaces : (face G d '' exterior G d).Finite) :
    0 < (face G d '' exterior G d).ncard := by
  obtain ⟨p,hp,_⟩ := exists_unbounded_face hd
  exact (Set.ncard_pos hfaces).mpr ⟨face G d p,p,hp,rfl⟩

/-- WEAK CURVED PLANAR EULER for the ORIGINAL native finite drawing,
including disconnected graphs, bridges and parallel edges. Finite actual
faces are an independently proved geometric input in the source-cut
application. The proof deletes actual cycle edges, using the proved Jordan
face merger, and ends in a genuine nonempty finite forest. No polygonal
realization, two-connectedness, Euler inequality or count identity is input. -/
theorem IsDrawing.weak_curved_planar_euler
    {β : Type*} {G : Graph Plane β} {d : β → ℝ → Plane} [G.Finite]
    (hd : G.IsDrawing d) (hV : V(G).Nonempty)
    (hfaces : (face G d '' exterior G d).Finite) :
    (2 : ℤ) ≤ (V(G).ncard : ℤ) - E(G).ncard + (face G d '' exterior G d).ncard := by
  classical
  suffices aux : ∀ (n : ℕ) (H : Graph Plane β),H.Finite → E(H).ncard ≤ n →
      H.IsDrawing d → V(H).Nonempty → (face H d '' exterior H d).Finite →
      (2 : ℤ) ≤ (V(H).ncard : ℤ) - E(H).ncard + (face H d '' exterior H d).ncard by
    exact aux E(G).ncard G inferInstance le_rfl hd hV hfaces
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hfin hn hdraw hv hF
    let : H.Finite := hfin
    by_cases hac : H.IsAcyclic
    · have hforest := hac.edge_count_add_one_le_vertices hv
      have hpos := hdraw.full_face_count_pos hF
      omega
    · have hex : ∃ e,H.LiesOnCycle e := by
        simpa only [isAcyclic_iff,not_forall,not_not] using hac
      obtain ⟨e,he⟩ := hex
      let : (H.deleteEdges ({e} : Set β)).Finite := Finite.of_le deleteEdges_le
      have hdelDraw : (H.deleteEdges {e}).IsDrawing d := hdraw.mono deleteEdges_le
      obtain ⟨hFdel,hFcount⟩ := hdraw.cycle_edge_deletion_face_count he hF
      have hEpos := (Set.ncard_pos (finite_edgeSet H)).mpr ⟨e,he.edge_mem⟩
      have hEdel : E(H.deleteEdges {e}).ncard + 1 = E(H).ncard := by
        rw [edgeSet_deleteEdges,Set.ncard_sdiff_singleton_of_mem he.edge_mem]
        omega
      have hVdel : V(H.deleteEdges {e}) = V(H) := vertexSet_deleteEdges _ _
      have hsmall : E(H.deleteEdges {e}).ncard < n := by omega
      have hweak := ih E(H.deleteEdges {e}).ncard hsmall (H.deleteEdges {e})
        inferInstance le_rfl hdelDraw (hVdel.symm ▸ hv) hFdel
      rw [hVdel] at hweak
      omega

end Graph
