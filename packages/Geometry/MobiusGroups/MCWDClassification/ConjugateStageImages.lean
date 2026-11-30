module
public import MCWDClassification.ConjugateStageSubgroups

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

section
variable {A G : Type*} [Group A] [Group G] [DecidableEq A] (S : Finset A) (w : A)

/-- The whole generated subgroup, not only its finite generators, lies in the normal closure. -/
theorem conjugateStage_closure_le_normalClosure (n : ℕ) :
    Subgroup.closure (finiteConjugateStage S w n : Set A) ≤
      Subgroup.normalClosure ({w} : Set A) :=
  (Subgroup.closure_le _).mpr (finiteConjugateStage_mem_normalClosure S w n)

/-- The generated finite-stage subgroups lie in the limit kernel. -/
theorem conjugateStage_closure_le_ker (ρ : A →* G) (hw : ρ w = 1) (n : ℕ) :
    Subgroup.closure (finiteConjugateStage S w n : Set A) ≤ ρ.ker :=
  (conjugateStage_closure_le_normalClosure S w n).trans
    (normalClosure_singleton_le_ker ρ w hw)

/-- Representation images of the stages remain finitely generated. -/
theorem conjugateStage_image_fg (ρ : A →* G) (n : ℕ) :
    Group.FG ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ) := by
  classical
  rw [MonoidHom.map_closure]
  have heq : ρ '' (finiteConjugateStage S w n : Set A) =
      ((finiteConjugateStage S w n).image ρ : Set G) := by simp
  rw [heq]
  infer_instance

/-- The distinguished image is present in every generated image subgroup. -/
theorem conjugateStage_image_self_mem (ρ : A →* G) (n : ℕ) :
    ρ w ∈ (Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ := by
  exact ⟨w, Subgroup.subset_closure (finiteConjugateStage_self_mem S w n), rfl⟩

/-- Nontriviality of the distinguished image makes every stage image nontrivial. -/
theorem conjugateStage_image_ne_bot (ρ : A →* G) (hw : ρ w ≠ 1) (n : ℕ) :
    (Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ ≠ ⊥ := by
  intro heq
  have hmem := conjugateStage_image_self_mem S w ρ n
  rw [heq] at hmem
  exact hw hmem

/-- The stage conjugation inclusion survives under each representation. -/
theorem conjugateStage_image_conjugate_le (ρ : A →* G) (n : ℕ) (a : A) (ha : a ∈ S) :
    ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ).map
      (MulAut.conj (ρ a)).toMonoidHom ≤
      (Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A)).map ρ := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨a * z * a⁻¹, ?_, ?_⟩
  · apply finiteConjugateStage_conjugate_closure_le S w n a ha
    exact ⟨z, hz, rfl⟩
  · simp

end
end MCWDClassification
