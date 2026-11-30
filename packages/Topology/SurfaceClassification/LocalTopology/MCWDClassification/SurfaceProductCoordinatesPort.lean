module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original product-coordinate primitives; Apache-2.0.
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
All selected statements and proof bodies unchanged. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLImage
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsHPolytope.prod {P : Set E} {Q : Set F} (hP : IsHPolytope P) (hQ : IsHPolytope Q) :
    IsHPolytope (P ×ˢ Q) := by
  obtain ⟨hPc, ι, hι, l, c, rfl⟩ := hP
  obtain ⟨hQc, κ, hκ, m, d, rfl⟩ := hQ
  let _ := hι
  let _ := hκ
  refine ⟨hPc.prod hQc, ι ⊕ κ, inferInstance,
    Sum.elim (fun i => (l i).comp (LinearMap.fst ℝ E F))
      (fun j => (m j).comp (LinearMap.snd ℝ E F)), Sum.elim c d, ?_⟩
  ext x
  simp only [mem_prod, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]

theorem IsPolyhedron.prod {P : Set E} {Q : Set F} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q) :
    IsPolyhedron (P ×ˢ Q) := by
  obtain ⟨ι, hι, C, hC, rfl⟩ := hP
  obtain ⟨κ, hκ, D, hD, rfl⟩ := hQ
  let _ := hι
  let _ := hκ
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ×ˢ D p.2,
    fun p => (hC p.1).prod (hD p.2), ?_⟩
  ext x
  simp only [mem_prod, mem_iUnion, Prod.exists]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨i, j, hi, hj⟩,
    fun ⟨i, j, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩

theorem isPolyhedron_prod_singleton {P : Set E} (hP : IsPolyhedron P) (a : ℝ) :
    IsPolyhedron (P ×ˢ ({a} : Set ℝ)) := by
  rw [← Icc_self a]
  exact hP.prod isHPolytope_Icc.isPolyhedron

variable [FiniteDimensional ℝ E]

theorem IsPolyhedron.isPLHomeomorphOn_prod_const {P : Set E} (hP : IsPolyhedron P) (a : ℝ) :
    IsPLHomeomorphOn (fun x : E => (x, a)) P (P ×ˢ {a}) := by
  let f := (AffineMap.id ℝ E).prod (AffineMap.const ℝ E a)
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    ((isPiecewiseAffineOn_of_affine f isOpen_univ).mono_of_isPolyhedron hP (subset_univ _))
  exact ⟨fun _ hx => ⟨hx, rfl⟩, fun _ _ _ _ heq => congrArg Prod.fst heq,
    fun y hy => ⟨y.1, hy.1, Prod.ext rfl hy.2.symm⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsHPolytope.prod
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPolyhedron.prod
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPolyhedron_prod_singleton
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPolyhedron.isPLHomeomorphOn_prod_const
