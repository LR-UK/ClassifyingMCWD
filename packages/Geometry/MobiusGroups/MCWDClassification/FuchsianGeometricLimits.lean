module
public import MCWDClassification.FuchsianFixedPointFree
public import MCWDClassification.DeckTorsionFree
public import MCWDClassification.EventualGeometricLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Hurwitz excludes interior fixed points for nonidentity elements of a
geometric limit of torsion-free Fuchsian groups. -/
theorem fuchsian_limit_fixed_point_free
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut))
    (A : DiscAut) (hA : A ∈ Γ) (hne : A ≠ 1) (a : unitDisc) : A.val a ≠ a := by
  intro hfix
  obtain ⟨e, he, ht⟩ := hg.2 A hA
  have hn : ∀ᶠ n in atTop, e n ≠ 1 :=
    ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.and hn)
  have hs : Tendsto (fun n : ℕ => N + n) atTop atTop :=
    (show StrictMono (fun n : ℕ => N + n) from fun i j hij => Nat.add_lt_add_left hij N).tendsto_atTop
  apply hne
  apply discAut_limit_eq_one_of_fixed_point (fun n => e (N + n)) A (ht.comp hs) _ a hfix
  intro n b
  obtain ⟨hm, hne'⟩ := hN (N + n) (Nat.le_add_right N n)
  let γ : H (N + n) := ⟨e (N + n), hm⟩
  have hγ : γ ≠ 1 := fun h => hne' (congrArg Subtype.val h)
  exact fuchsian_fixed_point_free (H (N + n)) (hH (N + n)) γ hγ b

/-- The full geometric limit, not just its identity component, is
 torsion-free. -/
theorem fuchsian_limit_torsionFree
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut)) :
    IsTorsionFreeSubgroup Γ.toSubgroup := by
  apply discSubgroup_torsionFree_of_fixed_point_free
  intro e he a
  exact fuchsian_limit_fixed_point_free H hH Γ hg e.val e.property
    (fun h => he (Subtype.ext h)) a

end MCWDClassification
