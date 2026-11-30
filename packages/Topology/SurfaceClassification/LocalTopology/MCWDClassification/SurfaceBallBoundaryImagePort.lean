module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original BallReplacement:17–26. Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/
public import MCWDClassification.SurfaceSimplexBoundaryImagePort
@[expose] public section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem IsPLHomeomorphOn.isPLSphere_image_stdSimplexBoundary {n : ℕ} {P : Set E}
    {f : (Fin (n + 2) → ℝ) → E}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P) :
    IsPLSphere n (f '' stdSimplexBoundary (n + 1)) := by
  classical
  let B := simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)
  let _ : Finite B.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have h := (isPLSphere_simplexBoundary_std n).of_isPLHomeomorphOn
    (hf.restrict (isPolyhedron_space B) (simplexBoundary_stdVertices_space_subset n))
  rwa [simplexBoundary_stdVertices_space] at h

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.isPLSphere_image_stdSimplexBoundary
