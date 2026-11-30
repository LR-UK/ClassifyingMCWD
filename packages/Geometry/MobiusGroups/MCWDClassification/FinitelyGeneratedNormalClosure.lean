module
public import MCWDClassification.ConjugateStageExhaustion

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification
variable {A : Type*} [Group A] [DecidableEq A]

/-- A finitely generated group admits a finite symmetric generating set. -/
theorem exists_finite_symmetric_generators [Group.FG A] :
    ∃ S : Finset A, (∀ a ∈ S, a⁻¹ ∈ S) ∧ Subgroup.closure (S : Set A) = ⊤ := by
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG (G := A)
  refine ⟨T ∪ T.image Inv.inv, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_union_left _ (by simpa using hb)
  · apply top_unique
    rw [← hT]
    exact Subgroup.closure_mono Finset.subset_union_left

/-- Finite normal-closure preparation used in the candidate reference's proof.
The stage generators are explicit finite sets; no small-neighbourhood or hull
conclusion is included in this construction. -/
theorem exists_finite_normalClosure_stages [Group.FG A] (w : A) :
    ∃ (S : Finset A) (T : ℕ → Finset A),
      (∀ a ∈ S, a⁻¹ ∈ S) ∧ Subgroup.closure (S : Set A) = ⊤ ∧
      Monotone T ∧ (∀ n, w ∈ T n) ∧
      (∀ n, Group.FG (Subgroup.closure (T n : Set A))) ∧
      (∀ n a, a ∈ S →
        (Subgroup.closure (T n : Set A)).map (MulAut.conj a).toMonoidHom ≤
          Subgroup.closure (T (n + 1) : Set A)) ∧
      (∀ x, x ∈ Subgroup.normalClosure ({w} : Set A) ↔
        ∃ n, x ∈ Subgroup.closure (T n : Set A)) := by
  obtain ⟨S, hinv, hgen⟩ := exists_finite_symmetric_generators (A := A)
  refine ⟨S, finiteConjugateStage S w, hinv, hgen,
    finiteConjugateStage_monotone S w, finiteConjugateStage_self_mem S w,
    finiteConjugateStage_group_fg S w, ?_, ?_⟩
  · exact finiteConjugateStage_conjugate_closure_le S w
  · intro x
    exact mem_normalClosure_iff_mem_conjugateStage S w x hinv hgen

end MCWDClassification
