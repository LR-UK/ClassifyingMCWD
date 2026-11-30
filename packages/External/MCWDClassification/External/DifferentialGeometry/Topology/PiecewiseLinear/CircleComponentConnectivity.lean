module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.ConnectedSpace

public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.StarComplex
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.Polyhedra

@[expose] public section
set_option backward.isDefEq.respectTransparency false


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem edgeGraph_connected_of_isConnected_space
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsConnected K.space) : (SimplicialComplex.edgeGraph K).Connected := by
  let _ : Finite K.vertices := (SimplicialComplex.finite_vertices K).to_subtype
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  let a : K.vertices := ⟨v, K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)⟩
  let _ : Nonempty K.vertices := ⟨a⟩
  refine ⟨fun u w => ?_⟩
  by_contra huw
  let P : Set E := ⋃ z : {z : K.vertices //
      (SimplicialComplex.edgeGraph K).Reachable u z}, closedStar K z
  let Q : Set E := ⋃ z : {z : K.vertices //
      ¬(SimplicialComplex.edgeGraph K).Reachable u z}, closedStar K z
  have hP : IsClosed P := isClosed_iUnion_of_finite fun z => by
    rw [← starComplex_space K z z.1.2]
    let _ : Finite (starComplex K z).faces := (starComplex_faces_finite K z).to_subtype
    exact (isPolyhedron_space (starComplex K z)).isClosed
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun z => by
    rw [← starComplex_space K z z.1.2]
    let _ : Finite (starComplex K z).faces := (starComplex_faces_finite K z).to_subtype
    exact (isPolyhedron_space (starComplex K z)).isClosed
  have hcover : K.space ⊆ P ∪ Q := by
    rw [space_eq_iUnion_closedStar K]
    apply iUnion_subset
    intro z y hy
    by_cases hz : (SimplicialComplex.edgeGraph K).Reachable u z
    · exact Or.inl (mem_iUnion.mpr ⟨⟨z, hz⟩, hy⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨z, hz⟩, hy⟩)
  have huP : (u : E) ∈ K.space ∩ P := by
    refine ⟨K.vertices_subset_space u.2, mem_iUnion.mpr ⟨⟨u, SimpleGraph.Reachable.rfl⟩, ?_⟩⟩
    exact mem_closedStar_of_singleton_mem K u.2
  have hwQ : (w : E) ∈ K.space ∩ Q := by
    refine ⟨K.vertices_subset_space w.2, mem_iUnion.mpr ⟨⟨w, huw⟩, ?_⟩⟩
    exact mem_closedStar_of_singleton_mem K w.2
  obtain ⟨y, -, hyP, hyQ⟩ := isPreconnected_closed_iff.mp hK.isPreconnected P Q hP hQ hcover
    ⟨_, huP⟩ ⟨_, hwQ⟩
  obtain ⟨z, hyz⟩ := mem_iUnion.mp hyP
  obtain ⟨z', hyz'⟩ := mem_iUnion.mp hyQ
  rw [← starComplex_space K z z.1.2] at hyz
  rw [← starComplex_space K z' z'.1.2] at hyz'
  obtain ⟨s, hs, hys⟩ := (starComplex K z).mem_space_iff.mp hyz
  obtain ⟨t, ht, hyt⟩ := (starComplex K z').mem_space_iff.mp hyz'
  have hinter := K.inter_subset_convexHull hs.1 ht.1 ⟨hys, hyt⟩
  obtain ⟨p, hp⟩ := convexHull_nonempty_iff.mp ⟨y, hinter⟩
  have hpK : p ∈ K.vertices := K.down_closed hs.1
    (Finset.singleton_subset_iff.mpr hp.1) (Finset.singleton_nonempty p)
  let p' : K.vertices := ⟨p, hpK⟩
  have hzp : (SimplicialComplex.edgeGraph K).Reachable z p' := by
    by_cases h : z = p'
    · exact h ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨h, by
        apply K.down_closed hs.2
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hp.1
        · simp⟩
  have hz'p : (SimplicialComplex.edgeGraph K).Reachable z' p' := by
    by_cases h : z' = p'
    · exact h ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨h, by
        apply K.down_closed ht.2
        · intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hp.2
        · simp⟩
  exact z'.2 (z.2.trans (hzp.trans hz'p.symm))

end DifferentialGeometry.Topology.PiecewiseLinear
