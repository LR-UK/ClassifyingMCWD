module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PolygonalSchoenflies declarations; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfacePolygonalSchoenfliesPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem IsPLBall.isArc {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPLBall 1 A) : Schoenflies.IsArc A := by
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hA
  exact ⟨f, hf.isPiecewiseAffineOn.continuousOn, hf.bijOn.injOn, hf.image_eq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLBall.isArc
