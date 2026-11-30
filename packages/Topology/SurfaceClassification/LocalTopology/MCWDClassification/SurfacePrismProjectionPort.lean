module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PrismBoundary; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceProductCoordinatesPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPolyhedron.isPLHomeomorphOn_fst_prod_const {P : Set E} (hP : IsPolyhedron P) (a : ℝ) :
    IsPLHomeomorphOn (Prod.fst : E × ℝ → E) (P ×ˢ {a}) P := by
  have h := hP.isPLHomeomorphOn_prod_const a
  exact h.symm.congr fun x hx => (congrArg Prod.fst (h.bijOn.invOn_invFunOn.2 hx)).symm

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPolyhedron.isPLHomeomorphOn_fst_prod_const
