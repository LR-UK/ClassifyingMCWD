module
public import MCWDClassification.InfiniteRadiusTrivialLimit

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The complete radius alternative in Lemma 4.3, original lines 779--782,
including identification of the limit group in the infinite-radius case. -/
theorem limit_group_radius_alternative
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    ((Γ : Set DiscAut) = {1} ∧
      Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
      ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
        ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z := by
  rcases L.orbit_radius_dichotomy hs with ht | hdec
  · exact Or.inl ⟨L.limit_group_trivial_of_radius_tendsto_top Γ hg ht, ht⟩
  · exact Or.inr hdec

end MCWDClassification.PreferredDiscLift
