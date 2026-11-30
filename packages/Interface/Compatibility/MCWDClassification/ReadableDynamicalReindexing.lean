module
public import MCWDClassification.ReadableDynamicalFamilyEquivalences

@[expose] public section
noncomputable section
open Set TopologicalSpace
namespace MCWDClassificationPalomar

/-- Reindex a proved family by the public forward domains. Domain casts stay in this proof. -/
theorem planeDynamicalFoliation_of_reindexed_family
    (f : ℂ → ℂ) (V : ℕ → Opens ℂ)
    (hdomain : ∀ n, forwardDomain f (V 0) n = (V n : Set ℂ))
    (C : (n : ℕ) → SingularFoliation (V n))
    (hstep : ∀ n a, f '' (C n).leafSet a ⊆ (C (n+1)).leafSet (f a)) :
    planeDynamicalFoliation f (V 0) (C 0) := by
  let D : (n : ℕ) → SingularFoliation (forwardDomain f (V 0) n) :=
    fun n => (hdomain n).symm ▸ C n
  refine ⟨D, ?_, ?_⟩
  · rfl
  · intro n a
    dsimp only [D]
    simpa only [SingularFoliation.leafSet_cast] using hstep n a

end MCWDClassificationPalomar
#print axioms MCWDClassificationPalomar.planeDynamicalFoliation_of_reindexed_family
