module
public import MCWDClassification.Prop52ParabolicBoundaryConvergence
public import MCWDClassification.DiscFixedPointRoots

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The quadratic coefficient is nonzero for a disc automorphism acting
without an interior fixed point. -/
theorem prop52_free_discAut_center_ne_zero (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) :
    (e.val.symm discZero : ℂ) ≠ 0 := by
  intro h
  apply hf discZero
  apply Subtype.ext
  rw [discAutCircle_spec]
  change (discAutCircle e : ℂ) *
    ((0 - (e.val.symm discZero : ℂ)) / (1 - conj (e.val.symm discZero : ℂ) * 0)) = 0
  simp [h]

/-- Both quadratic roots, with multiplicity and the two Vieta identities.
Keeping multiplicity is needed at parabolic stages. -/
theorem prop52_quadratic_roots_sum_product (A B C : ℂ) (hA : A ≠ 0) :
    ∃ x y : ℂ, A * x ^ 2 + B * x + C = 0 ∧
      A * y ^ 2 + B * y + C = 0 ∧
      A * (x + y) + B = 0 ∧ C = A * x * y := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim A B C)
  let x := (-B + s) / (2 * A)
  let y := (-B - s) / (2 * A)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · simpa only [pow_two] using (quadratic_eq_zero_iff hA hs x).mpr (Or.inl rfl)
  · simpa only [pow_two] using (quadratic_eq_zero_iff hA hs y).mpr (Or.inr rfl)
  · dsimp [x, y]
    field_simp
    ring
  · dsimp [x, y]
    dsimp [discrim] at hs
    field_simp
    linear_combination -hs

/-- A free disc automorphism has a full pair of boundary roots, counted
with multiplicity, satisfying the Vieta identity even at parabolic stages. -/
theorem prop52_free_discAut_boundary_pair_data (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) :
    ∃ a b : ClosedDisc,
      a ∈ discBoundaryFixedPoints e ∧ b ∈ discBoundaryFixedPoints e ∧
      discBoundaryFixedPoints e = {a, b} ∧
      conj (e.val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
        ((discAutCircle e : ℂ) - 1) = 0 := by
  let A : ℂ := conj (e.val.symm discZero : ℂ)
  let B : ℂ := (discAutCircle e : ℂ) - 1
  let C : ℂ := -(discAutCircle e : ℂ) * (e.val.symm discZero : ℂ)
  have hA : A ≠ 0 := by
    intro h
    exact prop52_free_discAut_center_ne_zero e hf (by simpa [A] using congrArg conj h)
  obtain ⟨x, y, hx, hy, hsum, hprod⟩ := prop52_quadratic_roots_sum_product A B C hA
  have hnot (q : ℂ) (hq : A * q ^ 2 + B * q + C = 0) : ¬ ‖q‖ < 1 := by
    intro hlt
    let w : unitDisc := ⟨q, mem_ball_zero_iff.mpr hlt⟩
    have heq : discAutClosedSelfMap e (discIntoClosedDisc w) = discIntoClosedDisc w := by
      apply (discAutClosed_fixed_iff_equation e _).mpr
      simpa only [discAutFixedEquation, discIntoClosedDisc, w, A, B, C,
        sub_eq_add_neg, neg_mul] using hq
    rw [discAutClosedSelfMap_agrees] at heq
    exact hf w (Subtype.ext (congrArg (fun v : ClosedDisc => (v : ℂ)) heq))
  have hnx : 1 ≤ ‖x‖ := le_of_not_gt (hnot x hx)
  have hny : 1 ≤ ‖y‖ := le_of_not_gt (hnot y hy)
  have hnprod : ‖x‖ * ‖y‖ = 1 := by
    have hnorm := congrArg norm hprod
    have hCA : ‖C‖ = ‖A‖ := by simp [C, A]
    rw [hCA, norm_mul, norm_mul] at hnorm
    have hnormA : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    nlinarith [norm_pos_iff.mpr hA]
  have hxeq : ‖x‖ = 1 := by nlinarith
  have hyeq : ‖y‖ = 1 := by nlinarith
  let a : ClosedDisc := ⟨x, mem_closedBall_zero_iff.mpr hxeq.le⟩
  let b : ClosedDisc := ⟨y, mem_closedBall_zero_iff.mpr hyeq.le⟩
  have hax : a ∈ discBoundaryFixedPoints e := by
    refine ⟨hxeq, (discAutClosed_fixed_iff_equation e a).mpr ?_⟩
    simpa only [discAutFixedEquation, a, A, B, C, sub_eq_add_neg, neg_mul] using hx
  have hby : b ∈ discBoundaryFixedPoints e := by
    refine ⟨hyeq, (discAutClosed_fixed_iff_equation e b).mpr ?_⟩
    simpa only [discAutFixedEquation, b, A, B, C, sub_eq_add_neg, neg_mul] using hy
  refine ⟨a, b, hax, hby, ?_, hsum⟩
  apply Subset.antisymm
  · intro q hq
    have hroot : A * (q : ℂ) ^ 2 + B * (q : ℂ) + C = 0 := by
      simpa only [discAutFixedEquation, A, B, C, sub_eq_add_neg, neg_mul] using
        (discAutClosed_fixed_iff_equation e q).mp hq.2
    have hfactor : A * ((q : ℂ) - x) * ((q : ℂ) - y) = 0 := by
      linear_combination hroot - (q : ℂ) * hsum - hprod
    rcases (mul_eq_zero.mp hfactor) with h | h
    · have hqx : (q : ℂ) = x := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hA)
      exact mem_insert_iff.mpr (Or.inl (Subtype.ext hqx))
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp h))))
  · intro q hq
    rcases mem_insert_iff.mp hq with h | h
    · simpa only [h] using hax
    · simpa only [mem_singleton_iff.mp h] using hby

end MCWDClassification
