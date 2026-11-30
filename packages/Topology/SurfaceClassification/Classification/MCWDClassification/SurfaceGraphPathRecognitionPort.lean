module
/- Selected original OneManifoldClassification; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CircleManifoldClassification
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section
open Set Topology
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

open Classical in
theorem exists_longest_path [Nonempty V] [Finite G.edgeSet] :
    ∃ (u v : V) (p : G.Walk u v) (_ : p.IsPath),
      ∀ (u' v' : V) (p' : G.Walk u' v') (_ : p'.IsPath), p'.length ≤ p.length := by
  let _ := Fintype.ofFinite G.edgeSet
  let s := {n | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    fun n ⟨_, _, _, hp, hn⟩ => hn ▸ hp.isTrail.length_le_card_edgeFinset
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨_, ⟨⟨u, v, p, hp, _⟩, hn⟩⟩ :=
    hs.exists_maximal ⟨0, ⟨x, x, Walk.nil, by simp⟩⟩
  refine ⟨u, v, p, hp, fun u' v' p' hp' => ?_⟩
  have h := hn ⟨u', v', p', hp', Eq.refl p'.length⟩
  omega

open Classical in
theorem exists_spanning_path_of_connected_degree_one_or_two [Finite V]
    (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 2)
    (hleaf : ∃ v, (G.neighborSet v).ncard = 1) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.toSubgraph = ⊤ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : G.LocallyFinite := fun _ => Fintype.ofFinite _
  let _ : Nonempty V := hconn.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := G.exists_longest_path
  obtain ⟨b, hb⟩ := hleaf
  have hbne : (G.neighborSet b).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hb]; decide)
  obtain ⟨c, hbc⟩ := hbne
  have hpos : 0 < p.length := by
    have hle := hmax b c hbc.toWalk hbc.isPath_toWalk
    rw [hbc.length_toWalk] at hle
    omega
  have hverts : p.toSubgraph.verts = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    rw [p.mem_verts_toSubgraph]
    by_contra hx
    obtain ⟨q, hq⟩ := hconn.exists_isPath u x
    obtain ⟨⟨⟨a, z⟩, haz⟩, _, ha, hz⟩ :=
      q.exists_boundary_dart {z | z ∈ p.support} p.start_mem_support hx
    change G.Adj a z at haz
    change a ∈ p.support at ha
    change z ∉ p.support at hz
    obtain ⟨i, hia, hile⟩ := p.mem_support_iff_exists_getVert.mp ha
    subst a
    by_cases hi0 : i = 0
    · subst i
      rw [p.getVert_zero] at haz
      have hlong := hmax z v (p.cons haz.symm) (hp.cons hz)
      simp only [Walk.length_cons] at hlong
      omega
    by_cases hil : i = p.length
    · rw [hil, p.getVert_length] at haz
      have hlong := hmax u z (p.concat haz) (hp.concat hz haz)
      simp only [Walk.length_concat] at hlong
      omega
    · have hstrict :
          p.toSubgraph.neighborSet (p.getVert i) ⊂ G.neighborSet (p.getVert i) := by
        apply (p.toSubgraph.neighborSet_subset _).ssubset_of_mem_notMem
        · exact haz
        · intro h
          exact hz (p.mem_verts_toSubgraph.mp
            (p.toSubgraph.neighborSet_subset_verts _ h))
      have hlt := Set.ncard_lt_ncard hstrict
      rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 (by omega)] at hlt
      rcases hdegree (p.getVert i) with hi | hi <;> omega
  have hclassify (x : V) :
      x = u ∨ x = v ∨ ∃ i, x = p.getVert i ∧ i ≠ 0 ∧ i < p.length := by
    have hx : x ∈ p.support := by
      apply p.mem_verts_toSubgraph.mp
      rw [hverts]
      exact mem_univ x
    obtain ⟨i, hix, hile⟩ := p.mem_support_iff_exists_getVert.mp hx
    by_cases hi0 : i = 0
    · left
      subst i
      simpa only [p.getVert_zero] using hix.symm
    by_cases hil : i = p.length
    · right
      left
      rw [hil, p.getVert_length] at hix
      exact hix.symm
    · exact Or.inr (Or.inr ⟨i, hix.symm, hi0, by omega⟩)
  have hbendpoint : b = u ∨ b = v := by
    rcases hclassify b with hbu | hbv | ⟨i, hbi, hi0, hil⟩
    · exact Or.inl hbu
    · exact Or.inr hbv
    · have hsub := p.toSubgraph.neighborSet_subset (p.getVert i)
      have hle := Set.ncard_le_ncard hsub
      rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil, ← hbi, hb] at hle
      omega
  have hleafNeighbor : p.toSubgraph.neighborSet b = G.neighborSet b := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset b)
    rw [hb]
    rcases hbendpoint with hbu | hbv
    · rw [hbu, hp.neighborSet_toSubgraph_startpoint (by
          rw [Walk.not_nil_iff_lt_length]
          exact hpos)]
      simp
    · rw [hbv, hp.neighborSet_toSubgraph_endpoint (by
          rw [Walk.not_nil_iff_lt_length]
          exact hpos)]
      simp
  have hinternalNeighbor (i : ℕ) (hi0 : i ≠ 0) (hil : i < p.length) :
      p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    have hsub := p.toSubgraph.neighborSet_subset (p.getVert i)
    apply Set.eq_of_subset_of_ncard_le hsub
    have hle := Set.ncard_le_ncard hsub
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil] at hle ⊢
    rcases hdegree (p.getVert i) with hi | hi
    · omega
    · omega
  have hadjOfNeighborEq {x y : V}
      (heq : p.toSubgraph.neighborSet x = G.neighborSet x) (hxy : G.Adj x y) :
      p.toSubgraph.Adj x y := by
    change y ∈ p.toSubgraph.neighborSet x
    rw [heq]
    exact hxy
  refine ⟨u, v, p, hp, ?_⟩
  apply SimpleGraph.Subgraph.ext
  · simpa using hverts
  · apply funext
    intro x
    apply funext
    intro y
    apply propext
    change p.toSubgraph.Adj x y ↔ G.Adj x y
    constructor
    · exact p.toSubgraph.adj_sub
    · intro hxy
      rcases hclassify x with hxu | hxv | ⟨i, hxi, hi0, hil⟩
      · by_cases hxb : x = b
        · rw [hxb] at hxy ⊢
          exact hadjOfNeighborEq hleafNeighbor hxy
        · rcases hclassify y with hyu | hyv | ⟨j, hyj, hj0, hjl⟩
          · exact False.elim (hxy.ne (hxu.trans hyu.symm))
          · have hyb : y = b := by rcases hbendpoint with hbu | hbv <;> grind
            rw [hyb] at hxy ⊢
            exact (hadjOfNeighborEq hleafNeighbor hxy.symm).symm
          · rw [hyj] at hxy ⊢
            exact (hadjOfNeighborEq (hinternalNeighbor j hj0 hjl) hxy.symm).symm
      · by_cases hxb : x = b
        · rw [hxb] at hxy ⊢
          exact hadjOfNeighborEq hleafNeighbor hxy
        · rcases hclassify y with hyu | hyv | ⟨j, hyj, hj0, hjl⟩
          · have hyb : y = b := by rcases hbendpoint with hbu | hbv <;> grind
            rw [hyb] at hxy ⊢
            exact (hadjOfNeighborEq hleafNeighbor hxy.symm).symm
          · exact False.elim (hxy.ne (hxv.trans hyv.symm))
          · rw [hyj] at hxy ⊢
            exact (hadjOfNeighborEq (hinternalNeighbor j hj0 hjl) hxy.symm).symm
      · rw [hxi] at hxy ⊢
        exact hadjOfNeighborEq (hinternalNeighbor i hi0 hil) hxy

open Classical in
theorem exists_pathGraphIsoOfConnectedDegreeOneOrTwo [Fintype V]
    (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 2)
    (hleaf : ∃ v, (G.neighborSet v).ncard = 1) :
    Nonempty (pathGraph (Fintype.card V) ≃g G) := by
  obtain ⟨u, v, p, hp, htop⟩ :=
    G.exists_spanning_path_of_connected_degree_one_or_two hconn hdegree hleaf
  have e : pathGraph (p.length + 1) ≃g G := by
    let e' := hp.pathGraphIsoToSubgraph
    rw [htop] at e'
    exact Subgraph.topIso.comp e'
  have hcard : p.length + 1 = Fintype.card V := by
    simpa using Fintype.card_congr e.toEquiv
  rw [← hcard]
  exact ⟨e⟩

end SimpleGraph

#print axioms SimpleGraph.exists_longest_path
#print axioms SimpleGraph.exists_spanning_path_of_connected_degree_one_or_two
#print axioms SimpleGraph.exists_pathGraphIsoOfConnectedDegreeOneOrTwo
