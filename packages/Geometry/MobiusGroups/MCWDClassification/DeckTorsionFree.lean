module
public import MCWDClassification.FiniteOrderDiscFixedPoint
public import MCWDClassification.FuchsianGroups
public import MCWDClassification.LimitDeckFixedPointFree

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A subgroup acting freely on the disc is torsion-free, since every
finite-order disc automorphism has an interior fixed point. -/
theorem discSubgroup_torsionFree_of_fixed_point_free (H : Subgroup DiscAut)
    (hf : ∀ (e : H), e ≠ 1 → ∀ a : unitDisc, e.val.val a ≠ a) :
    IsTorsionFreeSubgroup H := by
  rw [isTorsionFreeSubgroup_iff]
  intro e n hn hp
  by_contra he
  have hp' : e.val ^ n = 1 := congrArg Subtype.val hp
  obtain ⟨a, ha⟩ := discAut_fixed_point_of_pow_eq_one e.val n hn hp'
  exact hf e he a ha

/-- Universal-covering deck groups are torsion-free. -/
theorem discDeckGroup_torsionFree
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) : IsTorsionFreeSubgroup (discDeckGroup p) :=
  discSubgroup_torsionFree_of_fixed_point_free _ (discDeckGroup_fixed_point_free p)

namespace PreferredDiscLift
/-- The geometric limit deck group is torsion-free by the checked Hurwitz
fixed-point argument and the finite-order fixed-point theorem. -/
theorem limit_deck_torsionFree
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    IsTorsionFreeSubgroup Γ.toSubgroup := by
  apply discSubgroup_torsionFree_of_fixed_point_free
  intro e he a
  exact L.limit_deck_fixed_point_free Γ hg e.val e.property
    (fun h => he (Subtype.ext h)) a
end PreferredDiscLift
end MCWDClassification
