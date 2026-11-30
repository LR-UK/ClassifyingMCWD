module
public import MCWDClassification.NamedEdgeDegreeTwoCycles
public import Schoenflies.Graph.PathGraph

@[expose] public section
noncomputable section
open Set
open scoped Graph
namespace Graph
variable {α β : Type*} {G : Graph α β}

/-- Two distinct incident edge names saturate a degree-at-most-two vertex.
No simplicity assumption or quotient of parallel edge names is used. -/
theorem incident_eq_or_eq_of_two_incident_edges_degree_le_two [G.Finite]
    {x : α} {a b c : β} (hdeg : G.degree x ≤ 2) (hab : a ≠ b)
    (ha : G.Inc a x) (hb : G.Inc b x) (hc : G.Inc c x) : c = a ∨ c = b := by
  have hs : ({a,b} : Set β) ⊆ G.incidenceSet x := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb⟩
  have hn : (G.incidenceSet x).ncard ≤ ({a,b} : Set β).ncard := by
    simpa [hab] using (G.ncard_incidenceSet_le_degree x).trans hdeg
  have heq := Set.eq_of_subset_of_ncard_le hs hn (G.finite_incidenceSet x)
  have hm : c ∈ ({a,b} : Set β) := heq.symm ▸ hc
  simpa only [mem_insert_iff,mem_singleton_iff] using hm

/-- A loop already contributes two ends; a maximum-degree-two vertex can
have no other incident edge name. Singleton loops are therefore retained
in the cycle branch of the later classification. -/
theorem IsLoopAt.incident_eq_of_degree_le_two [G.Finite]
    {x : α} {e a : β} (hl : G.IsLoopAt e x) (hdeg : G.degree x ≤ 2)
    (ha : G.Inc a x) : a = e := by
  have hloop : 0 < (G.loopSet x).ncard := (Set.ncard_pos (G.finite_loopSet x)).2 ⟨e,hl⟩
  have hinc : (G.incidenceSet x).ncard ≤ 1 := by
    rw [degree_def] at hdeg
    omega
  have hs : ({e} : Set β) ⊆ G.incidenceSet x := singleton_subset_iff.mpr hl.inc
  have hn : (G.incidenceSet x).ncard ≤ ({e} : Set β).ncard := by simpa only [ncard_singleton] using hinc
  have heq := Set.eq_of_subset_of_ncard_le hs hn (G.finite_incidenceSet x)
  exact mem_singleton_iff.mp (show a ∈ ({e} : Set β) from heq.symm ▸ ha)

/-- A path with coincident endpoints is the empty path. This uses the
existing vertex-freshness definition directly, including the singleton. -/
theorem IsPath.eq_nil_of_endpoints_eq {u v : α} {P : List β}
    (hP : G.IsPath u P v) (huv : u = v) : P = [] := by
  subst v
  cases hP with
  | nil => rfl
  | cons hl hW hfresh => exact (hfresh hW.target_mem_walkVertices).elim

/-- An internal vertex of a genuine named-edge path has two distinct
incident path edge names. The path can have a single parallel edge in
other applications; no SimpleGraph coercion is introduced. -/
theorem IsPath.exists_two_incident_edges_at_internal_vertex
    {u v x : α} {P : List β} (hP : G.IsPath u P v)
    (hx : x ∈ G.walkVertices u P) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ a b,a ≠ b ∧ a ∈ P ∧ b ∈ P ∧ G.Inc a x ∧ G.Inc b x := by
  classical
  obtain ⟨A,B,hAB,hA,hB,_⟩ := hP.split hx
  obtain ⟨a,ha,hai⟩ := hA.reverse.isWalk.exists_inc_source (hA.reverse.ne_nil hxu)
  obtain ⟨b,hb,hbi⟩ := hB.isWalk.exists_inc_source (hB.ne_nil hxv)
  have haA : a ∈ A := List.mem_reverse.mp ha
  have hdis : ∀ a ∈ A,∀ b ∈ B,a ≠ b := (List.nodup_append.mp (hAB ▸ hP.nodup)).2.2
  refine ⟨a,b,fun heq => hdis a haA b hb heq,?_,?_,hai,hbi⟩
  · rw [hAB];exact List.mem_append_left _ haA
  · rw [hAB];exact List.mem_append_right _ hb

end Graph
