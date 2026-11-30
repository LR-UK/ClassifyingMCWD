module
public import MCWDClassification.NearIdentityCompactImage

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- Every compact subset of the unit disc is eventually covered inside a
fixed open disc on whose closure the near-identity maps are injective. The
strict containment leaves room for the common annular coordinate region. -/
theorem eventually_compact_subset_injective_openDisc_image
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ ball (0 : ℂ) 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ K ⊆ ball (0 : ℂ) R ∧ ∀ᶠ n in atTop,
      InjOn (g n) (closedBall (0 : ℂ) R) ∧ K ⊆ g n '' ball (0 : ℂ) R := by
  have hb : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ K ⊆ closedBall (0 : ℂ) r := by
    by_cases hne : K.Nonempty
    · obtain ⟨a, ha, hm⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖a‖, norm_nonneg _, mem_ball_zero_iff.mp (hKD ha),
        fun z hz => mem_closedBall_zero_iff.mpr (hm hz)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨r, hr, hr1, hKr⟩ := hb
  let R := (r + 1) / 2
  let T := (r + R) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrT : r < T := by dsimp [T]; linarith
  have hTR : T < R := by dsimp [T]; linarith
  refine ⟨R, lt_of_le_of_lt hr hrR, hR1, hKr.trans (closedBall_subset_ball hrR), ?_⟩
  filter_upwards [eventually_closedDisc_subset_image_of_locallyUniform_id g hg hlim
      hr hrT (hTR.trans hR1),
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR1] with n hc hi
  exact ⟨hi, hKr.trans (hc.trans (image_mono (closedBall_subset_ball hTR)))⟩

/-- Apply the compact-image theorem to the inverse coordinate image of a
compact model region. The entire region, not merely its joining segments,
is covered by a common injective disc restriction. -/
theorem eventually_inverse_coordinate_region_in_injective_image
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (Ω S : Set ℂ) (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (ψ : ℂ → ℂ) (hψ : ContinuousOn ψ Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1)) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ψ '' S ⊆ ball (0 : ℂ) R ∧ ∀ᶠ n in atTop,
      InjOn (g n) (closedBall (0 : ℂ) R) ∧
      ψ '' S ⊆ g n '' ball (0 : ℂ) R := by
  apply eventually_compact_subset_injective_openDisc_image g hg hlim (ψ '' S)
    (hS.image_of_continuousOn (hψ.mono hSΩ))
  rintro w ⟨z, hz, rfl⟩
  exact hmψ (hSΩ hz)

end MCWDClassification
