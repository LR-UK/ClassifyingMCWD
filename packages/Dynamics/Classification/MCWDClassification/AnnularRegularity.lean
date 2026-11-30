module
public import MCWDClassification.NearIdentityCompactInjectivity
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- The near-identity maps have no critical points on each fixed smaller
closed disc. Injectivity is used on a slightly larger open disc, so this
also covers the boundary of the chosen compact pullback region. -/
theorem eventually_deriv_ne_zero_on_closedDisc
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R, deriv (g n) z ≠ 0 := by
  let S := (R + 1) / 2
  have hRS : R < S := by dsimp [S]; linarith
  have hS : S < 1 := by dsimp [S]; linarith
  have hsub : ball (0 : ℂ) S ⊆ ball (0 : ℂ) 1 := ball_subset_ball hS.le
  filter_upwards [eventually_injOn_closedDisc_of_locallyUniform_id g hg hlim hS] with n hn
  intro z hz
  exact TauCeti.deriv_ne_zero_of_injOn ((hg n).mono hsub) isOpen_ball
    (hn.mono ball_subset_closedBall) ((mem_closedBall.mp hz).trans_lt hRS)

/-- In a univalent translation coordinate the pulled-back holomorphic
potential also has no critical points on the compact joining-arc region
(Theorem 4.7, original lines 914--915). -/
theorem eventually_coordinate_deriv_ne_zero_on_closedDisc
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (hm : ∀ n, MapsTo (g n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hi : InjOn φ (ball (0 : ℂ) 1)) {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R,
      deriv (φ ∘ g n) z ≠ 0 := by
  filter_upwards [eventually_deriv_ne_zero_on_closedDisc g hg hlim hR] with n hn
  intro z hz
  have hzD : z ∈ ball (0 : ℂ) 1 := (mem_closedBall.mp hz).trans_lt hR
  have hgD := hm n hzD
  have hgn := (hg n).differentiableAt (isOpen_ball.mem_nhds hzD)
  have hφn := hφ.differentiableAt (isOpen_ball.mem_nhds hgD)
  rw [deriv_comp z hφn hgn]
  exact mul_ne_zero (TauCeti.deriv_ne_zero_of_injOn hφ isOpen_ball hi hgD) (hn z hz)

end MCWDClassification
