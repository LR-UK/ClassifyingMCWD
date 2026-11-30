module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PrismBoundary; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfacePrismThreeProduct
public import MCWDClassification.SurfacePrismCoordinateTrianglePort
public import MCWDClassification.SurfaceFrontierFinrankPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem boundaryComplex_space_prism [d : DecidableEq (E × ℝ)]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {a b : ℝ} (hab : a < b)
    (A : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite A.faces]
    (hAspace : A.space = K.space ×ˢ Icc a b) :
    (boundaryComplex 3 A).space =
      K.space ×ˢ {a, b} ∪ (boundaryComplex 2 K).space ×ˢ Icc a b := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq (Fin 2 → ℝ) := Classical.decEq _
  let _ : DecidableEq ((Fin 2 → ℝ) × ℝ) := Classical.decEq _
  obtain ⟨T, hTfin, hTspace⟩ := isPLBall_coordinate_triangle.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 2 T.space := hTspace.symm ▸ isPLBall_coordinate_triangle
  obtain ⟨t, ht⟩ := hT
  obtain ⟨k, hk⟩ := hK
  let f := k ∘ Function.invFunOn t (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f T.space K.space := ht.symm.trans hk
  have hI : IsPLBall 1 (Icc a b) := isPLBall_Icc hab
  have hprod : IsPLBall 3 (T.space ×ˢ Icc a b) := isPLBall_three_prod ⟨t, ht⟩ hI
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hTman := (show IsPLBall 2 T.space from ⟨t, ht⟩).isCombinatorialManifoldWithBoundary
  have hTfront : frontier T.space = (boundaryComplex 2 T).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) T hTman
  have hRfront : frontier R.space = (boundaryComplex 3 R).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp [Module.finrank_prod])
      R hR.isCombinatorialManifoldWithBoundary
  have hboundary : (boundaryComplex 3 R).space =
      T.space ×ˢ {a, b} ∪ (boundaryComplex 2 T).space ×ˢ Icc a b := by
    rw [← hRfront, hRspace, frontier_prod_eq, (isPolyhedron_space T).isClosed.closure_eq,
      frontier_Icc hab.le, hTfront, isClosed_Icc.closure_eq]
  have hmap : IsPLHomeomorphOn (Prod.map f id) R.space A.space := by
    rw [hRspace, hAspace]
    exact hf.prodMap hI.isPolyhedron.isPLHomeomorphOn_id
  rw [boundaryComplex_space_of_isPLHomeomorphOn R A hR.isCombinatorialManifoldWithBoundary hmap,
    hboundary, image_union, prodMap_image_prod, prodMap_image_prod, image_id, image_id,
    hf.image_eq, ← boundaryComplex_space_of_isPLHomeomorphOn T K hTman hf]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.boundaryComplex_space_prism
