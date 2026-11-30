module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original CircleAnnulusIsotopy; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfaceDiskPseudoIsotopyPort
public import MCWDClassification.SurfacePrismSquarePort
public import MCWDClassification.SurfaceFrontierFinrankPort
public import MCWDClassification.SurfaceBoundaryExtensionPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isPolyhedron_zero_one_pair : IsPolyhedron ({0, 1} : Set ℝ) := by
  have h : ({0, 1} : Set ℝ) = Icc (0 : ℝ) 0 ∪ Icc (1 : ℝ) 1 := by
    rw [Icc_self, Icc_self, singleton_union]
  rw [h]
  exact isHPolytope_Icc.isPolyhedron.union isHPolytope_Icc.isPolyhedron

theorem exists_isPLHomeomorphOn_unitSquare_of_fixed_endpoints
    {w : ℝ → ℝ} (hw : IsPLHomeomorphOn w (Icc 0 1) (Icc 0 1)) (hw0 : w 0 = 0) (hw1 : w 1 = 1) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Ψ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Ψ (x, 0) = (x, 0)) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Ψ (x, 1) = (w x, 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Ψ (0, t) = (0, t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Ψ (1, t) = (1, t)) := by
  classical
  have hQ : IsPLBall 2 (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isPLBall_unit_square
  obtain ⟨A, hAfin, hAspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite A.faces := hAfin.to_subtype
  have hAball : IsPLBall 2 A.space := hAspace ▸ hQ
  have hfront : frontier A.space = (boundaryComplex 2 A).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod] : Module.finrank ℝ (ℝ × ℝ) = 1 + 1) A
      hAball.isCombinatorialManifoldWithBoundary
  have hbd : (boundaryComplex 2 A).space =
      Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ) ∪
        (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hfront, hAspace, frontier_prod_eq, isClosed_Icc.closure_eq,
      frontier_Icc (zero_le_one : (0 : ℝ) ≤ 1)]
    ext z
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  set θ : ℝ × ℝ → ℝ × ℝ := fun z => if z.2 = 1 then (w z.1, z.2) else z with hθdef
  have hsing : IsPolyhedron ({1} : Set ℝ) := by
    rw [← Icc_self (1 : ℝ)]
    exact isHPolytope_Icc.isPolyhedron
  have hW1poly : IsPolyhedron (Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) :=
    isPolyhedron_prod_singleton isHPolytope_Icc.isPolyhedron 1
  have hW0poly : IsPolyhedron
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    (isPolyhedron_prod_singleton isHPolytope_Icc.isPolyhedron 0).union
      (isPolyhedron_zero_one_pair.prod isHPolytope_Icc.isPolyhedron)
  have hθ1 : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ))
      (Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ)) := by
    refine (hw.prodMap hsing.isPLHomeomorphOn_id).congr ?_
    rintro z ⟨-, hz2⟩
    have hz2' : z.2 = 1 := hz2
    simp only [hθdef, ite_eq_left hz2']
    rfl
  have hθid : EqOn θ id
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rintro z hz
    by_cases hz2 : z.2 = 1
    · simp only [hθdef, ite_eq_left hz2]
      rcases hz with ⟨-, hzbot⟩ | ⟨hz1, -⟩
      · have hzbot' : z.2 = 0 := hzbot
        exact absurd (hz2.symm.trans hzbot') (by norm_num)
      · rcases hz1 with hz1 | hz1
        · have hz1' : z.1 = 0 := hz1
          rw [hz1', hw0]
          exact Prod.ext hz1'.symm rfl
        · have hz1' : z.1 = 1 := hz1
          rw [hz1', hw1]
          exact Prod.ext hz1'.symm rfl
    · simp only [hθdef, ite_eq_right hz2]
      rfl
  have hθ0 : IsPLHomeomorphOn θ
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hW0poly.isPLHomeomorphOn_id.congr hθid
  have hmeet : θ '' (Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ) ∩
      (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1)) =
      Icc (0 : ℝ) 1 ×ˢ ({1} : Set ℝ) ∩
        (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪ ({0, 1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    ((hθid.mono inter_subset_right).image_eq).trans (image_id _)
  have hθbd := hθ1.union hθ0 hW1poly hW0poly hmeet
  rw [← hbd] at hθbd
  obtain ⟨Ψ, hΨ, hΨbd⟩ :=
    exists_isPLHomeomorphOn_of_boundaryComplex (n := 1) A A hAball hAball hθbd
  refine ⟨Ψ, hAspace ▸ hΨ, fun x hx => ?_, fun x hx => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hmem : (x, (0 : ℝ)) ∈ (boundaryComplex 2 A).space := by
      rw [hbd]
      exact Or.inr (Or.inl ⟨hx, rfl⟩)
    rw [hΨbd hmem]
    exact ite_eq_right (by norm_num)
  · have hmem : (x, (1 : ℝ)) ∈ (boundaryComplex 2 A).space := by
      rw [hbd]
      exact Or.inl ⟨hx, rfl⟩
    rw [hΨbd hmem]
    exact ite_eq_left rfl
  · have hmem : ((0 : ℝ), t) ∈ (boundaryComplex 2 A).space := by
      rw [hbd]
      exact Or.inr (Or.inr ⟨Or.inl rfl, ht⟩)
    rw [hΨbd hmem]
    by_cases ht1 : t = 1
    · simp only [hθdef, ite_eq_left ht1, hw0]
    · exact ite_eq_right ht1
  · have hmem : ((1 : ℝ), t) ∈ (boundaryComplex 2 A).space := by
      rw [hbd]
      exact Or.inr (Or.inr ⟨Or.inr rfl, ht⟩)
    rw [hΨbd hmem]
    by_cases ht1 : t = 1
    · simp only [hθdef, ite_eq_left ht1, hw1]
    · exact ite_eq_right ht1

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPolyhedron_zero_one_pair
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_unitSquare_of_fixed_endpoints
