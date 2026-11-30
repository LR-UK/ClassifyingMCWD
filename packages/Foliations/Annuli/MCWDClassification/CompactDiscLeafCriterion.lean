module
public import MCWDClassification.UniformDiscLeafPullback

@[expose] public section
open Set Filter Metric AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- Near-identity convergence bounds all images of a compact disc in one
slightly larger compact disc. -/
theorem eventually_mapsTo_closedDisc_of_locallyUniform_id
    (g : ℕ → ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r R : ℝ} (hrR : r < R) (hR : R < 1) :
    ∀ᶠ n in atTop, MapsTo (g n) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) R) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt (hrR.trans hR)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) r)).mp (hlim.mono hsub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (R - r) (sub_pos.mpr hrR)] with n hn
  intro x hx
  have he := hn x hx
  change dist x (g n x) < R - r at he
  have ht := dist_triangle (g n x) x (0 : ℂ)
  have hx' := mem_closedBall.mp hx
  rw [dist_comm (g n x) x] at ht
  exact mem_closedBall.mpr (by linarith)

/-- On each fixed compact disc, equality of the limiting scalar coordinate
is eventually equivalent to membership in the same connected pulled-back
disc leaf. The compact-image condition is derived from convergence. -/
theorem eventually_disc_leaf_iff_coordinate_on_closedDisc
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hψ : ContinuousOn ψ Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ z ∈ Ω, φ (ψ z) = z)
    {r : ℝ} (hr1 : r < 1) :
    ∀ᶠ n in atTop, ∀ (ℓ : ℂ →ₗ[ℝ] ℝ) (x y : unitDisc),
      ‖(x : ℂ)‖ ≤ r → ‖(y : ℂ)‖ ≤ r →
      (y ∈ levelComponent (fun z : unitDisc => ℓ (φ (g n z))) x ↔
        ℓ (φ (g n x)) = ℓ (φ (g n y))) := by
  let R := (1 + r) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hAd : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt hR1
  filter_upwards [eventually_mapsTo_closedDisc_of_locallyUniform_id g hlim hrR hR1,
    eventually_same_disc_leaf_uniform_on_compacts g hg hlim Ω hΩ φ ψ hφ hmφ hψ hmψ hl hr
      (closedBall (0 : ℂ) R) (isCompact_closedBall _ _) hAd hr1] with n hm hn
  intro ℓ x y hx hy
  constructor
  · intro h
    exact (levelComponent_subset _ _ h).symm
  · exact hn ℓ x y hx hy (hm (mem_closedBall_zero_iff.mpr hx))
      (hm (mem_closedBall_zero_iff.mpr hy))

end MCWDClassification
