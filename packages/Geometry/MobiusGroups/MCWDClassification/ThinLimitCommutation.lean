module
public import MCWDClassification.Sections.Section02ContinuousLimits
public import MCWDClassification.VanishingRadiusSmallDeckTail
public import MCWDClassification.EssentialThinRadiusCriterion
public import MCWDClassification.DeckTorsionFree
public import MCWDClassification.InfinitesimalBasepoint

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Vanishing radii supply the small deck transformations needed for the
now unconditional geometric-limit commutation theorem. -/
theorem limit_commute_of_radius_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∀ e f : Γ, Commute e.val f.val := by
  obtain ⟨N, γ, hγ, ht⟩ := L.exists_small_deck_tail_of_radius_tendsto_zero hr
  let H : ℕ → ClosedSubgroup DiscAut := fun n => discDeckClosedSubgroup (L.cover (n + N))
  have hs : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  intro e f
  exact geometric_limit_commute_of_small_elements H (Γ : Set DiscAut)
    (fun n => ⟨discDeckGroup_discrete (L.cover (n + N)), discDeckGroup_torsionFree (L.cover (n + N))⟩)
    (hg.subsequence hs) γ hγ ht e.val f.val e.property f.property

/-- The thin, noncontracting branch supplies limit-group commutativity
without an additional classification assumption. -/
theorem limit_commute_of_essentiallyThin
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    ∀ e f : Γ, Commute e.val f.val := by
  have hs : Summable (fun i => 1 - F.distortion i z) := by
    by_contra hn
    exact hF ((F.infinitesimallyContracting_iff_at z).mpr
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => F.distortion_defect_nonneg n z)).mp hn))
  exact L.limit_commute_of_radius_tendsto_zero Γ hg
    ((L.essentiallyThin_iff_radius_tendsto_zero hs).mp hthin)

end MCWDClassification.PreferredDiscLift

