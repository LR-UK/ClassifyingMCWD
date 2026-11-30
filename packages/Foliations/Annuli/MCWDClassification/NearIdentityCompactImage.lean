module
public import MCWDClassification.NearIdentityCompactInjectivity
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The compact-image part of the near-identity step in the leaf-dynamics
proof: every fixed smaller closed disc is eventually covered inside a
larger compact disc. This complements compact-disc injectivity. -/
theorem eventually_closedDisc_subset_image_of_locallyUniform_id
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {r R : ℝ} (_hr : 0 ≤ r) (hrR : r < R) (hR : R < 1) :
    ∀ᶠ n in atTop, closedBall (0 : ℂ) r ⊆ g n '' closedBall (0 : ℂ) R := by
  let t := (R - r) / 2
  let δ := t / 8
  have ht : 0 < t := by dsimp [t]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    exact (mem_closedBall.mp hz).trans_lt hR
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) R)).mp (hlim.mono hsub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ,
    eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hR] with n hn hi
  intro w hw
  have hwR : w ∈ closedBall (0 : ℂ) R :=
    mem_closedBall.mpr ((mem_closedBall.mp hw).trans hrR.le)
  have hlocal : closedBall w t ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    have := dist_triangle z w (0 : ℂ)
    have hz' := mem_closedBall.mp hz
    have hw' := mem_closedBall.mp hw
    apply mem_closedBall.mpr
    dsimp [t] at hz'
    linarith
  have hdiff := (hg n).diffContOnCl_ball (hlocal.trans hsub)
  have hfreq : ∃ᶠ z in 𝓝 w, g n z ≠ g n w := by
    have he : ∀ᶠ z in 𝓝[≠] w, g n z ≠ g n w := by
      filter_upwards [(show ∀ᶠ z in 𝓝[≠] w, z ∈ ball w t from nhdsWithin_le_nhds (ball_mem_nhds w ht)),
        self_mem_nhdsWithin] with z hz hne
      intro heq
      have hezw := hi (hlocal (ball_subset_closedBall hz)) hwR heq
      exact hne hezw
    exact he.frequently.filter_mono nhdsWithin_le_nhds
  have hbound : ∀ z ∈ sphere w t, t - 2 * δ ≤ ‖g n z - g n w‖ := by
    intro z hz
    have hzR := hlocal (sphere_subset_closedBall hz)
    have hnz := hn z hzR
    have hnw := hn w hwR
    have htri := dist_triangle z (g n z) (g n w)
    have htri' := dist_triangle z (g n w) w
    have hdist : dist z w = t := mem_sphere.mp hz
    change dist z (g n z) < δ at hnz
    change dist w (g n w) < δ at hnw
    rw [← dist_eq_norm]
    rw [dist_comm (g n w) w] at htri'
    linarith
  have himage := hdiff.ball_subset_image_closedBall ht hbound hfreq
  have hwball : w ∈ ball (g n w) ((t - 2 * δ) / 2) := by
    have hnw := hn w hwR
    change dist w (g n w) < δ at hnw
    apply mem_ball.mpr
    dsimp [δ] at *
    linarith
  exact (image_mono hlocal) (himage hwball)

end MCWDClassification

