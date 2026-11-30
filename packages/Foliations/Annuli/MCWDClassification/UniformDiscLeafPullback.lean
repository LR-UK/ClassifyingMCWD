module
public import MCWDClassification.UniformCoordinateLeafPieces
public import MCWDClassification.DiscLeafMovingPoints

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- Uniform connected-leaf pullback for compactly controlled endpoints and
images. The joining segment is constructed in translation coordinates and
pulled back inside the unit disc. -/
theorem eventually_same_disc_leaf_uniform_on_compacts
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    (A : Set ℂ) (hA : IsCompact A) (hAd : A ⊆ ball (0 : ℂ) 1)
    {r : ℝ} (hr1 : r < 1) :
    ∀ᶠ n in atTop, ∀ (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : unitDisc),
      ‖(x : ℂ)‖ ≤ r → ‖(y : ℂ)‖ ≤ r → g n x ∈ A → g n y ∈ A →
      ℓ (φ (g n x)) = ℓ (φ (g n y)) →
      y ∈ levelComponent (fun z : unitDisc => ℓ (φ (g n z))) x := by
  classical
  by_cases hne : A.Nonempty
  swap
  · exact Filter.Eventually.of_forall (fun n ℓ x y _ _ hx _ _ => (hne ⟨g n x, hx⟩).elim)
  obtain ⟨B, hB, hBd, hseg⟩ := compact_uniform_coordinate_segments Ω hΩ φ ψ hφ hmφ hψ hmψ A hA hAd
  obtain ⟨a, ha⟩ := hne
  have haB : a ∈ B := hseg a ha a ha ⟨φ a, left_mem_segment ℝ _ _, hl a (hAd ha)⟩
  obtain ⟨c, hc, hmax⟩ := hB.exists_isMaxOn ⟨a, haB⟩ continuous_norm.continuousOn
  let ρ := max ‖c‖ r
  let R := (1 + ρ) / 2
  have hρ0 : 0 ≤ ρ := (norm_nonneg c).trans (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (mem_ball_zero_iff.mp (hBd hc)) hr1
  have hρR : ρ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hBr : B ⊆ closedBall (0 : ℂ) ρ := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((hmax hz).trans (le_max_left _ _))
  have hRd : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt hR1
  filter_upwards [eventually_closedDisc_subset_image_of_locallyUniform_id g hg hlim hρ0 hρR hR1,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR1] with n hcover hi
  intro ℓ x y hx hy hxa hya heq
  let S := segment ℝ (φ (g n x)) (φ (g n y))
  have hSΩ : S ⊆ Ω := hΩ.segment_subset (hmφ (hAd hxa)) (hmφ (hAd hya))
  have hconn : IsPreconnected (ψ '' S) :=
    (convex_segment _ _).isPreconnected.image ψ (hψ.mono hSΩ)
  have hCcover : ψ '' S ⊆ g n '' closedBall (0 : ℂ) R :=
    (hseg _ hxa _ hya).trans (hBr.trans hcover)
  apply mem_subdomain_levelComponent_of_compact_pullback (ball (0 : ℂ) 1) (g n)
    (fun z => ℓ (φ z)) (isCompact_closedBall (0 : ℂ) R) hRd
    ((hg n).continuousOn.mono hRd) hi hconn hCcover x y
  · exact mem_closedBall_zero_iff.mpr (hx.trans ((le_max_right _ _).trans hρR.le))
  · exact mem_closedBall_zero_iff.mpr (hy.trans ((le_max_right _ _).trans hρR.le))
  · exact ⟨φ (g n x), left_mem_segment ℝ _ _, hl _ (hAd hxa)⟩
  · exact ⟨φ (g n y), right_mem_segment ℝ _ _, hl _ (hAd hya)⟩
  · rintro z ⟨w, hw, rfl⟩
    rw [hr w (hSΩ hw)]
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
    simp only [map_add, map_smul, smul_eq_mul, ← heq]
    rw [← add_mul, hst, one_mul]

end MCWDClassification
