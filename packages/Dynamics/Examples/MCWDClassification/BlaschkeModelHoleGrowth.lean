module
public import MCWDClassification.BlaschkeModelInfiniteDomains
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification.ModelInfiniteHoleData

/-- All persistent deleted holes in row n, indexed by their actual closed
sets. Starting at stage n agrees with the source's final domain union. -/
def deletedHoles (D : ModelInfiniteHoleData) (n : ℕ) : Set (Set ℂ) :=
  {A | ∃ m, n ≤ m ∧ A ∈ (D.holes n m).holes}

/-- The new critical hole at stage m has a nonempty new full preimage in
every earlier row. This propagates the source's new-component construction
backwards through the actual surjective disc maps. -/
theorem new_part_nonempty (D : ModelInfiniteHoleData) {m : ℕ} (hm : 0 < m)
    {k : ℕ} (hkm : k ≤ m) :
    ((D.holes k m).support \ (D.holes k (m - 1)).support).Nonempty := by
  apply Nat.decreasingInduction (motive := fun k _ =>
    ((D.holes k m).support \ (D.holes k (m - 1)).support).Nonempty) ?_ ?_ hkm
  · intro k hk hnext
    obtain ⟨y, hy, hyold⟩ := hnext
    have hyD := (D.holes (k + 1) m).support_subset_disc hy
    have haa : |D.parameter k| < 1 := by
      simpa only [abs_of_pos (D.parameter_mem k).1] using (D.parameter_mem k).2
    obtain ⟨x, hx⟩ := (modelBlaschke (D.parameter k) haa).surjective_discMap ⟨y, hyD⟩
    have hxy : modelBlaschkeEval (D.parameter k) x = y := by
      have H := congrArg Subtype.val hx
      change (modelBlaschke (D.parameter k) haa).eval x = y at H
      simpa only [modelBlaschke_eval] using H
    refine ⟨x, ?_, ?_⟩
    · apply (D.preimage k m hk.le).symm.subset
      refine ⟨x.property, ?_⟩
      change modelBlaschkeEval (D.parameter k) x ∈ (D.holes (k + 1) m).support
      rw [hxy]
      exact hy
    · intro hxold
      have H := (D.preimage k (m - 1) (by omega)).subset hxold
      exact hyold (hxy ▸ H.2)
  · exact ⟨(modelBlaschkeCritical (D.parameter m) : ℂ),
      D.critical m m le_rfl, D.new_critical m hm⟩

/-- At every later stage a genuinely new hole appears in a fixed row. -/
theorem exists_new_hole (D : ModelInfiniteHoleData) {m k : ℕ}
    (hm : 0 < m) (hkm : k ≤ m) :
    ∃ A ∈ (D.holes k m).holes, A ∉ (D.holes k (m - 1)).holes := by
  obtain ⟨x, hx, hxold⟩ := D.new_part_nonempty hm hkm
  obtain ⟨A, hA, hxA⟩ := (D.holes k m).mem_support x |>.mp hx
  exact ⟨A, hA, fun hold => hxold ((D.holes k (m - 1)).member_subset_support hold hxA)⟩

/-- Each row has infinitely many distinct persistent deleted closed discs. -/
theorem deletedHoles_infinite (D : ModelInfiniteHoleData) (k : ℕ) :
    (D.deletedHoles k).Infinite := by
  classical
  have hnew : ∀ j : ℕ, ∃ A ∈ (D.holes k (k + j + 1)).holes,
      A ∉ (D.holes k (k + j)).holes := by
    intro j
    simpa only [Nat.add_sub_cancel] using
      D.exists_new_hole (m := k + j + 1) (k := k) (by omega) (by omega)
  choose A hA hnot using hnew
  have hne : ∀ i j : ℕ, i < j → A i ≠ A j := by
    intro i j hij heq
    apply hnot j
    rw [← heq]
    exact D.holes_mono k (k + i + 1) (k + j) (by omega) (by omega) (hA i)
  have hi : Injective A := by
    intro i j heq
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact hne i j h heq
    · exact hne j i h heq.symm
  apply (Set.infinite_range_of_injective hi).mono
  rintro B ⟨j, rfl⟩
  exact ⟨k + j + 1, by omega, hA j⟩

end MCWDClassification.ModelInfiniteHoleData
