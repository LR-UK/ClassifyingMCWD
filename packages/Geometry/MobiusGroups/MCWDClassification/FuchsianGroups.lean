module
public import MCWDClassification.DiscAutomorphismUniformModel
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A Fuchsian subgroup is discrete in the uniform topology on holomorphic
 disc automorphisms. Torsion-freeness is a separate hypothesis. -/
def IsFuchsian (H : ClosedSubgroup DiscAut) : Prop := DiscreteTopology H

/-- Ordinary group torsion-freeness, without assuming injectivity of all
 power maps on pairs of noncommuting elements. -/
def IsTorsionFreeSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : H, g ≠ 1 → ¬ IsOfFinOrder g

/-- The hypotheses on each group in Theorem 2.9 (lines 484–488). -/
def IsTorsionFreeFuchsian (H : ClosedSubgroup DiscAut) : Prop :=
  IsFuchsian H ∧ IsTorsionFreeSubgroup H.toSubgroup

/-- Equivalent formulation by absence of nontrivial roots of the identity. -/
theorem isTorsionFreeSubgroup_iff {G : Type*} [Group G] (H : Subgroup G) :
    IsTorsionFreeSubgroup H ↔
      ∀ (g : H) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := by
  constructor
  · intro h g n hn hpow
    by_contra hg
    exact h g hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  · intro h g hg hfin
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hg (h g n hn hp)

/-- Distinct natural powers of a nonidentity element remain distinct. -/
theorem torsionFreeSubgroup_pow_injective {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsTorsionFreeSubgroup H) (g : H) (hg : g ≠ 1) :
    Injective (fun n : ℕ => (g ^ n : H)) :=
  injective_pow_iff_not_isOfFinOrder.mpr (hH g hg)

/-- Algebraic infinitude used in the second sentence of the Theorem 2.9 proof.
 This is the set of group elements, not yet the orbit of a point of the disc. -/
theorem torsionFreeSubgroup_infinite_powers {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsTorsionFreeSubgroup H) (g : H) (hg : g ≠ 1) :
    (Set.range (fun n : ℕ => ((g ^ n : H) : G))).Infinite := by
  exact Set.infinite_range_of_injective (Subtype.val_injective.comp
    (torsionFreeSubgroup_pow_injective hH g hg))

end MCWDClassification
