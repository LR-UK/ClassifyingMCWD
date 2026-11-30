module
public import MCWDClassification.DiscBoundaryFixedPointExistence
public import MCWDClassification.FiniteOrderDiscFixedPoint

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- An automorphism without interior fixed points has no two-cycle in the
closed disc. Its square would fix the two points and a third boundary fixed
point, hence be the identity, contradicting the finite-order theorem. -/
theorem discAut_no_closed_two_cycle (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) (x y : ClosedDisc) (hxy : x ≠ y)
    (hx : discAutClosedSelfMap e x = y) (hy : discAutClosedSelfMap e y = x) : False := by
  obtain ⟨c, hc⟩ := exists_discBoundaryFixedPoint_of_no_interior_fixed_point e hf
  have hxc : x ≠ c := by
    intro h
    have hfix : discAutClosedSelfMap e x = x := by simpa [← h] using hc.2
    exact hxy (hfix.symm.trans hx)
  have hyc : y ≠ c := by
    intro h
    have hfix : discAutClosedSelfMap e y = y := by simpa [← h] using hc.2
    exact hxy (hfix.symm.trans hy).symm
  have hxx : discAutClosedSelfMap (e * e) x = x := by rw [discAutClosedSelfMap_mul, hx, hy]
  have hyy : discAutClosedSelfMap (e * e) y = y := by rw [discAutClosedSelfMap_mul, hy, hx]
  have hcc : discAutClosedSelfMap (e * e) c = c := by rw [discAutClosedSelfMap_mul, hc.2, hc.2]
  have he := discAut_eq_one_of_three_closed_fixed_points (e * e) x y c hxy hxc hyc hxx hyy hcc
  obtain ⟨z, hz⟩ := discAut_fixed_point_of_pow_eq_one e 2 (by decide) (by simpa [pow_two] using he)
  exact hf z hz

/-- A commuting fixed-point-free automorphism fixes every boundary fixed
point of a nonidentity automorphism: a three-point orbit is impossible, and
an orbit of length two is excluded by the preceding lemma. -/
theorem discBoundaryFixedPoints_subset_of_commute (e f : DiscAut) (he : e ≠ 1)
    (hf : ∀ z : unitDisc, f.val z ≠ z) (hc : Commute e f) :
    discBoundaryFixedPoints e ⊆ discBoundaryFixedPoints f := by
  intro x hx
  have h1 := mapsTo_discBoundaryFixedPoints_of_commute e f hc hx
  have h2 := mapsTo_discBoundaryFixedPoints_of_commute e f hc h1
  refine ⟨hx.1, ?_⟩
  rcases discBoundaryFixedPoints_no_three_distinct e he x
      (discAutClosedSelfMap f x) (discAutClosedSelfMap f (discAutClosedSelfMap f x))
      hx h1 h2 with h | h | h
  · exact h.symm
  · by_cases hfix : discAutClosedSelfMap f x = x
    · exact hfix
    · exact False.elim (discAut_no_closed_two_cycle f hf x (discAutClosedSelfMap f x)
        (fun heq => hfix heq.symm) rfl h.symm)
  · exact ((discAutClosedHomeomorph f).injective h).symm

/-- The shared-boundary-fixed-point implication used in Theorem 2.9,
restricted to the nonelliptic automorphisms supplied by the Fuchsian limit. -/
theorem discBoundaryFixedPoints_eq_of_commute (e f : DiscAut)
    (he : ∀ z : unitDisc, e.val z ≠ z) (hf : ∀ z : unitDisc, f.val z ≠ z)
    (hc : Commute e f) : discBoundaryFixedPoints e = discBoundaryFixedPoints f := by
  have he' : e ≠ 1 := by intro h; subst e; exact he discZero rfl
  have hf' : f ≠ 1 := by intro h; subst f; exact hf discZero rfl
  exact Subset.antisymm (discBoundaryFixedPoints_subset_of_commute e f he' hf hc)
    (discBoundaryFixedPoints_subset_of_commute f e hf' he hc.symm)

end MCWDClassification
