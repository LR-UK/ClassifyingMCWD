module
public import MCWDClassification.Prop52BoundaryQuadraticData

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- Two distinct boundary fixed points satisfy the Vieta sum identity. -/
theorem prop52_distinct_boundary_fixed_pair_sum (e : DiscAut) (a b : ClosedDisc)
    (hab : a ≠ b) (ha : a ∈ discBoundaryFixedPoints e)
    (hb : b ∈ discBoundaryFixedPoints e) :
    conj (e.val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
      ((discAutCircle e : ℂ) - 1) = 0 := by
  have hx := (discAutClosed_fixed_iff_equation e a).mp ha.2
  have hy := (discAutClosed_fixed_iff_equation e b).mp hb.2
  have heq : ((a : ℂ) - (b : ℂ)) *
      (conj (e.val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
        ((discAutCircle e : ℂ) - 1)) = 0 := by
    dsimp [discAutFixedEquation] at hx hy
    linear_combination hx - hy
  exact (mul_eq_zero.mp heq).resolve_left
    (sub_ne_zero.mpr (fun h => hab (Subtype.ext h)))

/-- A full boundary pair satisfies Vieta even when its two entries agree.
The multiplicity information comes from the actual quadratic roots. -/
theorem prop52_full_boundary_pair_sum (e : DiscAut)
    (hf : ∀ z : unitDisc, e.val z ≠ z) (a b : ClosedDisc)
    (hpair : discBoundaryFixedPoints e = {a, b}) :
    conj (e.val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
      ((discAutCircle e : ℂ) - 1) = 0 := by
  by_cases hab : a = b
  · subst b
    obtain ⟨x, y, hx, hy, _, hsum⟩ := prop52_free_discAut_boundary_pair_data e hf
    have hxa : x = a := by simpa only [hpair, insert_eq_of_mem (mem_singleton a), mem_singleton_iff] using hx
    have hya : y = a := by simpa only [hpair, insert_eq_of_mem (mem_singleton a), mem_singleton_iff] using hy
    simpa only [hxa, hya] using hsum
  · apply prop52_distinct_boundary_fixed_pair_sum e a b hab
    · rw [hpair]; exact mem_insert _ _
    · rw [hpair]; exact mem_insert_of_mem _ (mem_singleton b)

/-- Full boundary pairs of a nontrivial element in a free disc subgroup
also satisfy Vieta for every power, including the zero power. -/
theorem prop52_free_subgroup_power_boundary_pair_sum
    (J : Subgroup DiscAut)
    (hf : ∀ e : J, e ≠ 1 → ∀ v : unitDisc, e.val.val v ≠ v)
    (γ : J) (hne : γ ≠ 1) (a b : ClosedDisc)
    (hpair : discBoundaryFixedPoints γ.val = {a, b}) (m : ℕ) :
    conj (((γ ^ m).val).val.symm discZero : ℂ) * ((a : ℂ) + (b : ℂ)) +
      ((discAutCircle (γ ^ m).val : ℂ) - 1) = 0 := by
  by_cases hm : γ ^ m = 1
  · have hval : (γ ^ m).val = 1 := congrArg Subtype.val hm
    rw [hval]
    have hc : ((1 : DiscAut).val.symm discZero : ℂ) = 0 := rfl
    have hh : ((1 : DiscAut).val.symm discHalf : ℂ) = (1 : ℂ) / 2 := rfl
    rw [hc, discAutCircle_formula, hc, hh]
    norm_num
  · apply prop52_full_boundary_pair_sum (γ ^ m).val (hf (γ ^ m) hm) a b
    have hcomm : Commute γ.val (γ ^ m).val := by
      change Commute γ.val (γ.val ^ m)
      exact (Commute.refl γ.val).pow_right m
    rw [← discBoundaryFixedPoints_eq_of_commute γ.val (γ ^ m).val
      (hf γ hne) (hf (γ ^ m) hm) hcomm]
    exact hpair

end MCWDClassification
