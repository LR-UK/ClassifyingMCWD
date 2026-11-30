module
public import MCWDClassification.DiscCoverRegularLeafCharts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The regular compact region in the annular construction gives real
charts on the actual descended surface leaves (original lines 914--918). -/
theorem eventually_annular_surface_leaf_real_charts
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, DifferentiableOn ℂ (g n) (ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1))
    (hm : ∀ n, MapsTo (g n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (u : ∀ n, M n → ℝ)
    (hu : ∀ n (a : unitDisc), u n ((p n).projection a) = (φ (g n (a : ℂ))).im)
    {R : ℝ} (hR : R < 1) :
    ∀ᶠ n in atTop, ∀ a : unitDisc, ‖(a : ℂ)‖ ≤ R →
      ∃ V : Set (M n), IsOpen V ∧ (p n).projection a ∈ V ∧
        ∃ W : Set ℝ, IsOpen W ∧
          Nonempty (↥(levelComponent (u n) ((p n).projection a) ∩ V) ≃ₜ W) := by
  filter_upwards [eventually_coordinate_deriv_ne_zero_on_closedDisc
    g hg hlim hm φ hφ hi hR] with n hn
  intro a ha
  apply disc_cover_regular_leaf_real_chart (p n) (φ ∘ g n) (u n) a
  · exact (hφ.comp (hg n) (hm n)).analyticAt (isOpen_ball.mem_nhds a.property)
  · exact hn a (mem_closedBall_zero_iff.mpr ha)
  · exact hu n

end MCWDClassification
