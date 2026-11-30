module
public import MCWDClassification.DiscMatrixLiftDiscreteness
public import MCWDClassification.SmallCommutatorChains
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
open Set Topology
open scoped MatrixGroups Matrix.Norms.Operator
noncomputable section
namespace MCWDClassification

/-- Determinant-one compatible lifts as elements of the standard SL group. -/
def discSpecialLiftToSL (p : discSpecialMatrixLiftGroup) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨(discMatrixLiftRepresentation p.val : Matrix (Fin 2) (Fin 2) ℂ), by
    have h := p.property
    change Matrix.GeneralLinearGroup.det (discMatrixLiftRepresentation p.val) = 1 at h
    exact congrArg (fun u : ℂˣ => (u : ℂ)) h⟩

theorem discSpecialLiftToSL_toGL (p : discSpecialMatrixLiftGroup) :
    (discSpecialLiftToSL p).toGL = discMatrixLiftRepresentation p.val := by
  apply Units.ext
  rfl

/-- The standard SL topology identifies the lift topology with the topology
of the underlying matrix entries, not only the topology on GL. -/
theorem discSpecialLiftToSL_isEmbedding : IsEmbedding discSpecialLiftToSL := by
  have he : Matrix.SpecialLinearGroup.toGL ∘ discSpecialLiftToSL =
      (fun p : discSpecialMatrixLiftGroup => discMatrixLiftRepresentation p.val) :=
    funext discSpecialLiftToSL_toGL
  refine ⟨?_, ?_⟩
  · apply Matrix.SpecialLinearGroup.isInducing_toGL.of_comp_iff.mp
    rw [he]
    exact discSpecialMatrixLiftRepresentation_isEmbedding.isInducing
  · intro p q h
    apply discSpecialMatrixLiftRepresentation_isEmbedding.injective
    have h' := congrArg Matrix.SpecialLinearGroup.toGL h
    simpa only [discSpecialLiftToSL_toGL] using h'

/-- Discreteness in the matrix topology used by the operator norm estimates. -/
theorem isDiscrete_discSpecialLiftsOver_matrix_values
    (H : Subgroup DiscAut) [DiscreteTopology H] :
    IsDiscrete (Set.range (fun p : discSpecialLiftsOver H =>
      (discMatrixLiftRepresentation p.val.val : Matrix (Fin 2) (Fin 2) ℂ))) := by
  let := discrete_discSpecialLiftsOver H
  have he := (IsEmbedding.subtypeVal.comp discSpecialLiftToSL_isEmbedding).comp
    (IsEmbedding.subtypeVal : IsEmbedding (fun p : discSpecialLiftsOver H => p.val))
  exact he.isInducing.isDiscrete_range

/-- The checked commutator contraction theorem applies to the actual
matrix lifts of any discrete disc subgroup. -/
theorem discSpecialLift_commutator_chain_eventually_one
    (H : Subgroup DiscAut) [DiscreteTopology H]
    (a c : ℕ → GL (Fin 2) ℂ)
    (hcH : ∀ n, ∃ p : discSpecialLiftsOver H, discMatrixLiftRepresentation p.val.val = c n)
    (ha : ∀ n, ‖(a n : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16)
    (hc : ‖(c 0 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16)
    (hstep : ∀ n, c (n + 1) = a n * c n * (a n)⁻¹ * (c n)⁻¹) :
    ∀ᶠ n in Filter.atTop, c n = 1 := by
  let K : Set (Matrix (Fin 2) (Fin 2) ℂ) := Set.range
    (fun p : discSpecialLiftsOver H => (discMatrixLiftRepresentation p.val.val : Matrix (Fin 2) (Fin 2) ℂ))
  have hK : DiscreteTopology K := isDiscrete_iff_discreteTopology.mp (isDiscrete_discSpecialLiftsOver_matrix_values H)
  apply @small_commutator_chain_eventually_one_of_discrete
    (Matrix (Fin 2) (Fin 2) ℂ) Matrix.linftyOpNormedRing inferInstance
    K hK (by exact ⟨1, rfl⟩) a c ?_ ha hc hstep
  intro n
  obtain ⟨p, hp⟩ := hcH n
  exact ⟨p, congrArg (fun A : GL (Fin 2) ℂ => (A : Matrix (Fin 2) (Fin 2) ℂ)) hp⟩

end MCWDClassification



