module
public import MCWDClassification.FiniteConjugateStages

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

section
variable {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)

/-- Monotonicity retains all earlier stages. -/
theorem finiteConjugateStage_monotone : Monotone (finiteConjugateStage S w) :=
  monotone_nat_of_le_succ (finiteConjugateStage_subset_succ S w)

/-- The distinguished kernel element belongs to every finite stage. -/
theorem finiteConjugateStage_self_mem (n : ℕ) : w ∈ finiteConjugateStage S w n :=
  finiteConjugateStage_monotone S w (Nat.zero_le n) (by simp [finiteConjugateStage])

/-- Chosen generators conjugate each generated subgroup into the next one,
as required by the normal-closure argument in the candidate reference. -/
theorem finiteConjugateStage_conjugate_closure_le (n : ℕ) (a : A) (ha : a ∈ S) :
    (Subgroup.closure (finiteConjugateStage S w n : Set A)).map (MulAut.conj a).toMonoidHom ≤
      Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A) := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  intro x hx
  change a * x * a⁻¹ ∈ Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A)
  exact Subgroup.subset_closure (finiteConjugateStage_conj_mem S w n a ha x hx)

end
end MCWDClassification
