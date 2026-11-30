module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original FrontierBoundary; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceGeneralFrontierBoundaryPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem frontier_space_eq_boundaryComplex_space_of_finrank [FiniteDimensional ℝ E]
    [d : DecidableEq E] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) :
    frontier K.space = (boundaryComplex (n + 1) K).space := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq (EuclideanSpace ℝ (Fin (n + 1))) := Classical.decEq _
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hn)
  have he : IsPiecewiseAffineOn e K.space :=
    (isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
      (isPolyhedron_space K) (subset_univ _)
  obtain ⟨L, hLfin, hLspace⟩ :=
    ((isPolyhedron_space K).image_of_isPiecewiseAffineOn he
        e.injective.injOn).exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hf : IsPLHomeomorphOn e K.space L.space := by
    rw [hLspace]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isPolyhedron_space K) he
      e.injective.injOn.bijOn_image
  apply e.injective.image_injective
  calc
    e '' frontier K.space = frontier (e '' K.space) :=
      e.toContinuousLinearEquiv.toHomeomorph.image_frontier K.space
    _ = frontier L.space := congrArg frontier hLspace.symm
    _ = (boundaryComplex (n + 1) L).space :=
      frontier_space_eq_boundaryComplex_space (hK.of_isPLHomeomorphOn hf)
    _ = e '' (boundaryComplex (n + 1) K).space :=
      boundaryComplex_space_of_isPLHomeomorphOn K L hK hf

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.frontier_space_eq_boundaryComplex_space_of_finrank
