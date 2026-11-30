module
public import MCWDClassification.VanishingRadiusSmallDeckTail
public import MCWDClassification.GeometricLimitNondiscrete
public import MCWDClassification.EventualGeometricLimits

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Apply the checked first-exit argument underlying Theorem 2.9 to the
small deck maps supplied by vanishing radii. Torsion-freeness of the actual
deck groups remains an explicit prerequisite, not a public solution. -/
theorem limit_nondiscrete_of_vanishing_radius_of_torsionFree
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (hfree : ∀ n, IsTorsionFreeSubgroup (discDeckGroup (L.cover n)))
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ¬ DiscreteTopology Γ := by
  obtain ⟨N, γ, hγ, ht⟩ := L.exists_small_deck_tail_of_radius_tendsto_zero hr
  let H : ℕ → ClosedSubgroup DiscAut := fun n => discDeckClosedSubgroup (L.cover (n + N))
  have hs : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  have hg' : GeometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hg.subsequence hs)
  exact geometric_limit_not_discrete H Γ hg'
    (fun n => discDeckGroup_discrete (L.cover (n + N)))
    (fun n => hfree (n + N)) γ hγ ht

end MCWDClassification.PreferredDiscLift
