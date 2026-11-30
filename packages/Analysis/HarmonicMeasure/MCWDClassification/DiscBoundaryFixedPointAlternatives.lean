module
public import MCWDClassification.CommutingDiscBoundaryFixedPoints

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- A fixed-point-free disc automorphism has exactly one or two boundary
fixed points; this supplies the two cases in the translation classification. -/
theorem discBoundaryFixedPoints_singleton_or_pair (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) :
    (∃ a : ClosedDisc, discBoundaryFixedPoints e = {a}) ∨
      ∃ a b : ClosedDisc, a ≠ b ∧ discBoundaryFixedPoints e = {a, b} := by
  obtain ⟨a, ha⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point e hf
  have he : e ≠ 1 := by intro h; subst e; exact hf discZero rfl
  by_cases hs : discBoundaryFixedPoints e = {a}
  · exact Or.inl ⟨a, hs⟩
  · have hn : ¬ discBoundaryFixedPoints e ⊆ {a} := by
      intro h
      exact hs (Subset.antisymm h (singleton_subset_iff.mpr ha))
    obtain ⟨b, hb, hba⟩ := Set.not_subset.mp hn
    have hba' : b ≠ a := by simpa only [mem_singleton_iff] using hba
    refine Or.inr ⟨a, b, Ne.symm hba', ?_⟩
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hx
      rcases discBoundaryFixedPoints_no_three_distinct e he a b x ha hb hx with h | h | h
      · exact False.elim (hba' h.symm)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (rfl | rfl)
      · exact ha
      · exact hb

/-- A nontrivial commuting group acting freely on the disc has a common
boundary fixed point. Commutativity remains an explicit external input. -/
theorem exists_common_boundary_fixed_point_of_commute
    (H : ClosedSubgroup DiscAut)
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (hc : ∀ e f : H, Commute e.val f.val)
    (hn : ∃ e : H, e ≠ 1) :
    ∃ a : ClosedDisc, ‖(a : ℂ)‖ = 1 ∧ ∀ g : H, discAutClosedSelfMap g.val a = a := by
  obtain ⟨e, he⟩ := hn
  obtain ⟨a, ha⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point e.val (hf e he)
  refine ⟨a, ha.1, ?_⟩
  intro g
  by_cases hg : g = 1
  · subst g
    exact discAutClosedSelfMap_one a
  · have hS := discBoundaryFixedPoints_eq_of_commute e.val g.val (hf e he) (hf g hg) (hc e g)
    have hga : a ∈ discBoundaryFixedPoints g.val := hS ▸ ha
    exact hga.2

end MCWDClassification
