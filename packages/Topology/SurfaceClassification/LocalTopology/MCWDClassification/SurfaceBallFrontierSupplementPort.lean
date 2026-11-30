module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original BallFrontier; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceGeneralFrontierBoundaryPort
public import MCWDClassification.SurfaceBoundaryExtensionPort
public import MCWDClassification.SurfaceSimplexBoundaryImagePort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem IsPLHomeomorphOn.image_stdSimplexBoundary {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : (Fin (n + 2) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) P) :
    f '' stdSimplexBoundary (n + 1) = frontier P := by
  classical
  have hP : IsPLBall (n + 1) P := ⟨f, hf⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hfK : IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) K.space := hKP.symm ▸ hf
  have hK : IsPLBall (n + 1) K.space := ⟨f, hfK⟩
  rw [← hKP, frontier_space_eq_boundaryComplex_space (n := n)
      hK.isCombinatorialManifoldWithBoundary]
  have hboundary := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K hfK
  rw [simplexBoundary_stdVertices_space] at hboundary
  convert hboundary.symm using 1
  congr 2
  exact Subsingleton.elim _ _

theorem IsPLBall.interior_nonempty {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hP : IsPLBall (n + 1) P) :
    (interior P).Nonempty := by
  obtain ⟨f, hf⟩ := hP
  exact ⟨f (stdCenter n),
    mem_interior_image_of_isPLHomeomorphOn_stdSimplex hf (stdCenter_mem_openSimplex n)⟩

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.image_stdSimplexBoundary
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLBall.interior_nonempty
