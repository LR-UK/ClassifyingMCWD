module
public import MCWDClassification.DiscMatrixLiftEmbedding

@[expose] public section
open Set Topology
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- Determinant-one matrix lifts whose disc action belongs to H. -/
def discSpecialLiftsOver (H : Subgroup DiscAut) : Subgroup discSpecialMatrixLiftGroup :=
  H.comap discSpecialMatrixLiftProjection

/-- Over a discrete disc subgroup, determinant-one lifts are discrete.
The inverse image of the identity is open; the kernel calculation leaves
only I and -I, which the matrix topology separates. -/
theorem discrete_discSpecialLiftsOver (H : Subgroup DiscAut) [DiscreteTopology H] :
    DiscreteTopology (discSpecialLiftsOver H) := by
  let P : discSpecialLiftsOver H → H := fun p =>
    ⟨discSpecialMatrixLiftProjection p.val, p.property⟩
  let M : discSpecialLiftsOver H → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
    (discMatrixLiftRepresentation p.val.val : Matrix (Fin 2) (Fin 2) ℂ)
  have hP : Continuous P := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hM : Continuous M := by
    exact Units.continuous_val.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hker : IsOpen (P ⁻¹' {1}) := (isOpen_discrete _).preimage hP
  have hminus : IsOpen (M ⁻¹' ({-1} : Set (Matrix (Fin 2) (Fin 2) ℂ))ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage hM
  apply discreteTopology_of_isOpen_singleton_one
  convert hker.inter hminus using 1
  ext p
  constructor
  · intro hp
    subst p
    constructor
    · rfl
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1
      intro h
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
      norm_num at h00
  · rintro ⟨hp, hm⟩
    have hproj : discSpecialMatrixLiftProjection p.val = 1 :=
      congrArg Subtype.val hp
    rcases discSpecialMatrixLift_kernel_matrices p.val hproj with h | h
    · change p = 1
      apply Subtype.ext
      apply Subtype.ext
      apply discMatrixLiftRepresentation_injective
      apply Units.ext
      exact h
    · exact (hm h).elim

/-- The lift matrices form a discrete subset of the actual invertible
matrix group, with its standard topology. -/
theorem isDiscrete_discSpecialLiftsOver_matrix_range
    (H : Subgroup DiscAut) [DiscreteTopology H] :
    IsDiscrete (Set.range (fun p : discSpecialLiftsOver H =>
      discMatrixLiftRepresentation p.val.val)) := by
  let := discrete_discSpecialLiftsOver H
  exact (discSpecialMatrixLiftRepresentation_isEmbedding.comp
    (IsEmbedding.subtypeVal : IsEmbedding (fun p : discSpecialLiftsOver H => p.val))).isInducing.isDiscrete_range

end MCWDClassification

