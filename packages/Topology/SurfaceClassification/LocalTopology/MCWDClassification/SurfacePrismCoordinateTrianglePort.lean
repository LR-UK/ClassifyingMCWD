module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original Prism; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceProductCoordinatesPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLPath

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear


private theorem isPLBall_of_linear_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {P : Set E} (f : (Fin (n + 1) → ℝ) →ₗ[ℝ] E) (g : E → Fin (n + 1) → ℝ)
    (hf : MapsTo f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) P)
    (hg : MapsTo g P (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))))
    (hgf : LeftInvOn g f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)))) (hfg : RightInvOn g f P) :
    IsPLBall n P := by
  refine ⟨f, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_stdSimplex (Fin (n + 1))).isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope f.toAffineMap
      (isHPolytope_stdSimplex (Fin (n + 1)))) ?_⟩
  exact ⟨hf, hgf.injOn, fun y hy => ⟨g y, hg hy, hfg hy⟩⟩

theorem isPLBall_coordinate_triangle :
    IsPLBall 2 {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1} := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 1, v 2]
      map_add' := by intro v w; ext i; fin_cases i <;> rfl
      map_smul' := by intro a v; ext i; fin_cases i <;> rfl }
  let g := fun x : Fin 2 → ℝ => ![1 - x 0 - x 1, x 0, x 1]
  apply isPLBall_of_linear_coordinates (n := 2) f g
  · intro v hv
    have hsum : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hv.2
    refine ⟨hv.1 1, hv.1 2, ?_⟩
    change v 1 + v 2 ≤ 1
    linarith [hv.1 0]
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [g] <;> rcases hx with ⟨h0, h1, hsum⟩ <;> linarith
    · simp [g, Fin.sum_univ_three]
      ring
  · intro v hv
    have hsum : v 0 + v 1 + v 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hv.2
    ext i
    fin_cases i <;> simp [g, f]
    linarith
  · intro x _
    ext i
    fin_cases i <;> rfl

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_of_linear_coordinates
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_coordinate_triangle
