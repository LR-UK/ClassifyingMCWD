module
public import MCWDClassification.FiniteRamificationDefects

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification

/-- If the ramification in an actual domain is supported on a specified
finite subset, its extended total is the finite sum on that subset. -/
theorem totalRamification_eq_sum_of_finite_support
    {f : ℂ → ℂ} {X T : Set ℂ} (hT : T.Finite) (hTX : T ⊆ X)
    (hzero : ∀ z ∈ X, z ∉ T → ramificationMultiplicity f z = 0) :
    totalRamification f X = ∑ z ∈ hT.toFinset, ramificationMultiplicity f z := by
  classical
  let := hT.fintype
  apply le_antisymm
  · apply iSup_le
    intro s
    let sf := s.filter (fun z : X => (z : ℂ) ∈ T)
    have hsum : (∑ z ∈ sf, ramificationMultiplicity f z) =
        ∑ z ∈ s, ramificationMultiplicity f z := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzf
      exact hzero z z.property (by simpa [sf, hz] using hzf)
    rw [← hsum]
    have hinj : ∀ a ∈ sf, ∀ b ∈ sf, (a : ℂ) = (b : ℂ) → a = b := by
      intro a _ b _ h
      exact Subtype.ext h
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hT.mem_toFinset.mpr (Finset.mem_filter.mp ha).2
  · let e : T ↪ X := {
      toFun := fun z => ⟨z.val, hTX z.property⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (Subtype.val : X → ℂ) h) }
    let s : Finset X := Finset.univ.map e
    have heq : (∑ z ∈ s, ramificationMultiplicity f z) =
        ∑ z ∈ hT.toFinset, ramificationMultiplicity f z := by
      simp only [s, Finset.sum_map]
      exact (Finset.sum_subtype hT.toFinset (fun _ => Set.mem_toFinset)
        (ramificationMultiplicity f)).symm
    exact heq ▸ le_iSup (fun s : Finset X => ∑ z ∈ s, ramificationMultiplicity f z) s

end MCWDClassification
