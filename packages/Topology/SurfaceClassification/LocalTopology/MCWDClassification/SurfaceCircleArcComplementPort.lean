module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PolygonalSchoenflies; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfacePolygonalSchoenfliesPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem isPLBall_compl_openArc_of_isPLSphere_one {J A : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPLSphere 1 J) {p q : EuclideanSpace ℝ (Fin 2)}
    (hA : Schoenflies.IsArcBetween A p q) (hAJ : A ⊆ J) :
    IsPLBall 1 (J \ (A \ {p, q})) := by
  obtain ⟨B, hcut, -, hB⟩ := exists_isCutPair_of_isArcBetween_subset_isPLSphere hJ hA hAJ
  have heq : J \ (A \ {p, q}) = B := by
    rw [← hcut.union_eq]
    ext x
    have hx : (x ∈ A ∧ x ∈ B) ↔ x ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change x ∈ A ∩ B ↔ _
      rw [hcut.inter_eq]
    simp only [mem_sdiff, mem_union]
    tauto
  rwa [heq]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_compl_openArc_of_isPLSphere_one
