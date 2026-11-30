module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SphericalCircleExtension; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original statement retained; existing two-disk boundary-extension and piecewise-gluing proof assembled as recorded in provenance. -/
public import MCWDClassification.SurfaceSphereDiskPort
public import MCWDClassification.SurfaceBoundaryExtensionPort
public import MCWDClassification.SurfacePLHomeomorphGluingPort

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_eqOn_circle_of_isPLSphere_two
    {S J : Set E} {S' J' : Set F} (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ S) {g : E → F}
    (hg : IsPLHomeomorphOn g J J') (hJ'S' : J' ⊆ S') :
    ∃ G : E → F, IsPLHomeomorphOn G S S' ∧ EqOn G g J := by
  classical
  obtain ⟨D, A, hcover, hmeet, p, a, hp, ha, hpJ, haJ⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hS hJ hJS
  obtain ⟨D', A', hcover', hmeet', q, a', hq, ha', hqJ', haJ'⟩ :=
    exists_disk_decomposition_of_isPLSphere_one_subset_two hS' (hJ.of_isPLHomeomorphOn hg) hJ'S'
  have hg' : IsPLHomeomorphOn g (p '' stdSimplexBoundary 2) (q '' stdSimplexBoundary 2) := by
    rwa [hpJ, hqJ']
  obtain ⟨f, hf, hfg⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hp hq hg'
  have hgA : IsPLHomeomorphOn g (a '' stdSimplexBoundary 2) (a' '' stdSimplexBoundary 2) := by
    rwa [haJ, haJ']
  obtain ⟨fA, hfA, hfAg⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary ha ha' hgA
  have hfJ : EqOn f g J := by rwa [hpJ] at hfg
  have hfAJ : EqOn fA g J := by rwa [haJ] at hfAg
  have hD : IsPLBall 2 D := ⟨p, hp⟩
  have hA : IsPLBall 2 A := ⟨a, ha⟩
  have hffA : EqOn f fA (D ∩ A) := fun x hx =>
    (hfJ (hmeet.subset hx)).trans (hfAJ (hmeet.subset hx)).symm
  have himage : f '' (D ∩ A) = D' ∩ A' := by
    rw [hmeet, hmeet', hfJ.image_eq]
    exact hg.image_eq
  have h := hf.piecewise hfA hD.isPolyhedron hA.isPolyhedron hffA himage
  rw [hcover, hcover'] at h
  refine ⟨D.piecewise f fA, h, ?_⟩
  intro x hx
  exact (D.piecewise_eqOn f fA (inter_subset_left (hmeet.symm.subset hx))).trans (hfJ hx)

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_eqOn_circle_of_isPLSphere_two
