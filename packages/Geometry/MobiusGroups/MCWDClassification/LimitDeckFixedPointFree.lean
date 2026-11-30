module
public import MCWDClassification.DiscAutomorphismHurwitz
public import MCWDClassification.PreferredLiftBridges
public import MCWDClassification.EventualGeometricLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Hurwitz excludes interior fixed points of nonidentity elements in a
geometric limit of deck groups. This supplies the fixed-point-free input
for the limit-group structure in Lemma 4.3. -/
theorem limit_deck_fixed_point_free
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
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
  let γ : discDeckGroup (L.cover (N + n)) := ⟨e (N + n), hm⟩
  have hγ : γ ≠ 1 := fun h => hne' (congrArg Subtype.val h)
  exact discDeckGroup_fixed_point_free (L.cover (N + n)) γ hγ b

end MCWDClassification.PreferredDiscLift
