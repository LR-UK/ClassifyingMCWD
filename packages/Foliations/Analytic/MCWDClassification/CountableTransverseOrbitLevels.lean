module
public import MCWDClassification.CountableDeckLevels
public import MCWDClassification.PreferredLeafDynamics

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- All points which meet a prescribed orbit's transverse leaf at any
finite time have initial limit real coordinate in one countable set.
This uses the actual covering saturation and the limit-map recurrence. -/
theorem countable_levels_of_eventually_same_transverse_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc) (φ : unitDisc → ℂ)
    (hrec : ∀ n a, G n a = G (n + 1) (P.map n a))
    (ht : ∀ n, ∀ γ : discDeckGroup (P.cover n), ∃ t : ℝ, ∀ a,
      (φ (G n (γ.val.val a))).re = (φ (G n a)).re + t)
    (L : ∀ n, SingularAnalyticFoliation (F.U n))
    (hL : ∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a)
    (x : F.U 0) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ n (b : unitDisc),
      F.orbit ((P.cover 0).projection b) n ∈ (L n).leaf (F.orbit x n) →
      (φ (G 0 b)).re ∈ S := by
  let S : ℕ → Set ℝ := fun n => (fun b => (φ (G n b)).re) ''
    ((P.cover n).projection ⁻¹' (L n).leaf (F.orbit x n))
  have hc (n : ℕ) : (S n).Countable := by
    obtain ⟨a, ha⟩ := (P.cover n).surjective (F.orbit x n)
    dsimp only [S]
    rw [← ha, hL n a]
    exact countable_coordinate_image_cover_saturation (P.cover n)
      (fun b => (φ (G n b)).re) (ht n) a
  refine ⟨⋃ n, S n, Set.countable_iUnion hc, ?_⟩
  intro n b hb
  apply mem_iUnion.mpr
  refine ⟨n, liftedDiscIterate P.map 0 n b, ?_, ?_⟩
  · change (P.cover n).projection (liftedDiscIterate P.map 0 n b) ∈ (L n).leaf (F.orbit x n)
    rw [P.lifted_orbit_projects]
    exact hb
  · have he := limit_map_lifted_iterate_identity P.map G hrec 0 n b
    simpa only [Nat.zero_add] using congrArg (fun a => (φ a).re) he

end MCWDClassification.PreferredDiscLift
