module
public import MCWDClassification.SmallDeckSelection
public import MCWDClassification.VanishingInjectivity
public import MCWDClassification.PreferredLiftBridges
public import MCWDClassification.InjectivityCoverIndependence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Vanishing orbit radii give nonidentity deck maps tending to identity
after removing a finite prefix. This supplies the small transformations
used by Theorem 2.9 in the essentially thin case of Lemma 4.3. -/
theorem exists_small_deck_tail_of_radius_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ γ : ∀ n, discDeckGroup (L.cover (n + N)),
      (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (F.eventually_not_simplyConnected_of_radius_tendsto_zero z hr)
  let p (n : ℕ) := L.cover (n + N)
  have hn (n : ℕ) : ¬ SimplyConnectedSpace (F.U (n + N)) :=
    hN (n + N) (Nat.le_add_left N n)
  have he (n : ℕ) : injectivityRadius (p n) ((p n).projection discZero) =
      F.orbitInjectivityRadius (n + N) z := by
    rw [show (p n).projection discZero = F.orbit z (n + N) from L.cover_zero (n + N)]
    exact injectivityRadius_independent (p n) (F.discCover (n + N)) _
  have ht : Tendsto (fun n => injectivityRadius (p n) ((p n).projection discZero))
      atTop (𝓝 0) := by
    simpa only [he, Function.comp_def] using hr.comp (tendsto_add_atTop_nat N)
  obtain ⟨γ, hγ, hzero⟩ := exists_small_deck_maps_of_radius_tendsto_zero
    F (fun n => n + N) p hn ht
  refine ⟨N, γ, hγ, ?_⟩
  exact discAut_tendsto_one_of_fixedPointFree_and_zero (fun n => (γ n).val)
    (fun n a => discDeckGroup_fixed_point_free (p n) (γ n) (hγ n) a) hzero

end MCWDClassification.PreferredDiscLift
