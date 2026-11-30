module
public import MCWDClassification.NormalizedDiscFixedSets
public import MCWDClassification.DiscBoundaryFixedPointAlternatives

@[expose] public section
open Set Metric AreaDeficit.Surfaces
namespace MCWDClassification

/-- A nontrivial commuting free disc group has exactly the boundary fixed
set of any one nonidentity element as its common closed-disc fixed set. -/
theorem commuting_free_discGroup_fixedSet_eq
    (K : Subgroup DiscAut)
    (hf : ∀ g : K, g ≠ 1 → ∀ z : unitDisc, g.val.val z ≠ z)
    (hc : ∀ g h : K, Commute g.val h.val)
    (e : K) (he : e ≠ 1) :
    discGroupClosedFixedSet K = discBoundaryFixedPoints e.val := by
  ext p
  constructor
  · intro hp
    have hfix := hp e
    have hnorm : ‖(p : ℂ)‖ = 1 := by
      have hle : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.property
      apply le_antisymm hle
      by_contra h
      have hlt : ‖(p : ℂ)‖ < 1 := lt_of_not_ge h
      let z : unitDisc := ⟨p, mem_ball_zero_iff.mpr hlt⟩
      have hz : e.val.val z = z := by
        apply Subtype.ext
        have hh := congrArg (fun q : ClosedDisc => (q : ℂ)) hfix
        change discAutClosedSelfMap e.val (discIntoClosedDisc z) = discIntoClosedDisc z at hfix
        rw [discAutClosedSelfMap_agrees] at hfix
        exact congrArg (fun q : ClosedDisc => (q : ℂ)) hfix
      exact hf e he z hz
    exact ⟨hnorm, hfix⟩
  · intro hp g
    by_cases hg : g = 1
    · subst g
      exact discAutClosedSelfMap_one p
    · exact (discBoundaryFixedPoints_subset_of_commute e.val g.val
        (fun h => he (Subtype.ext h)) (hf g hg) (hc e g) hp).2

/-- The common fixed set of a nontrivial commuting free disc group has
one or two points, using the already checked automorphism alternative. -/
theorem commuting_free_discGroup_fixedSet_singleton_or_pair
    (K : Subgroup DiscAut)
    (hf : ∀ g : K, g ≠ 1 → ∀ z : unitDisc, g.val.val z ≠ z)
    (hc : ∀ g h : K, Commute g.val h.val)
    (e : K) (he : e ≠ 1) :
    (∃ a : ClosedDisc, discGroupClosedFixedSet K = {a}) ∨
      ∃ a b : ClosedDisc, a ≠ b ∧ discGroupClosedFixedSet K = {a, b} := by
  rw [commuting_free_discGroup_fixedSet_eq K hf hc e he]
  exact discBoundaryFixedPoints_singleton_or_pair e.val (hf e he)

end MCWDClassification
