module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original SurfaceSplitEuler; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceConvexProductPort
public import MCWDClassification.SurfaceEulerPolyhedraSupplementPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (J : Geometry.SimplicialComplex ℝ E) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hJ : IsPLSphere 1 J.space) {a b : ℝ} (hab : a ≤ b) {f : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (J.space ×ˢ Icc a b) A.space) :
    eulerChar A = 0 := by
  let c : Icc a b := ⟨a, le_rfl, hab⟩
  let e : ContinuousMap.HomotopyEquiv (J.space ×ˢ Icc a b) J.space :=
    (Homeomorph.Set.prod J.space (Icc a b)).toHomotopyEquiv.trans
      (DifferentialGeometry.HomotopyEquiv.productConvex J.space (convex_Icc a b) c)
  calc
    eulerChar A = Homology.eulerChar ℚ (TopCat.of A.space) := eulerChar_eq_singular A ℚ
    _ = Homology.eulerChar ℚ (TopCat.of (J.space ×ˢ Icc a b)) :=
      (Homology.eulerChar_eq_of_homeomorph ℚ hf.homeomorph).symm
    _ = Homology.eulerChar ℚ (TopCat.of J.space) :=
      Homology.eulerChar_eq_of_homotopyEquiv ℚ e
    _ = eulerChar J := (eulerChar_eq_singular J ℚ).symm
    _ = 0 := eulerChar_of_isPLSphere_one J hJ

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc
