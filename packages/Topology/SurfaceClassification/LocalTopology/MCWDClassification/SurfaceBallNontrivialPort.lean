module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original BallDensity; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceBallFrontierPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem IsPLBall.nontrivial {n : ℕ} {P : Set E} (hP : IsPLBall (n + 1) P) : P.Nontrivial := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨f (Pi.single 0 1), hf.bijOn.mapsTo (Convexity.StdSimplex.single_mem_coordinateSet ℝ 0),
    f (Pi.single 1 1), hf.bijOn.mapsTo (Convexity.StdSimplex.single_mem_coordinateSet ℝ 1), ?_⟩
  intro heq
  have h := congrFun (hf.bijOn.injOn (Convexity.StdSimplex.single_mem_coordinateSet ℝ 0)
    (Convexity.StdSimplex.single_mem_coordinateSet ℝ 1) heq) 0
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin (n + 2)) ≠ 1 by simp)] at h
  exact one_ne_zero h

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLBall.nontrivial
