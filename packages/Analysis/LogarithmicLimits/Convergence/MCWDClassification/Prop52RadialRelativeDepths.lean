module
public import MCWDClassification.Prop52NormalizedRadialRadii
public import MCWDClassification.Prop52CompactRadialDepthControl

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Actual relative lower radial depth is independent of the chosen base
phase and is governed by the SAME point's harmonic height. -/
theorem prop52_normalized_relative_inner_radius
    {M : Type*} [TopologicalSpace M] (B : TopologicalSpace.Opens M)
    (u : M → ℝ) (e : OpenPartialHomeomorph B ℂ) (a x : B) (l r t : ℝ)
    (ha : e a ≠ 0) (hx : e x ≠ 0)
    (hnorm : ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u x - l))) :
    (Real.exp (-(2 * Real.pi / t) * (r - l)) / ‖e a‖) / ‖e x / e a‖ =
      Real.exp (-(2 * Real.pi / t) * (r - u x)) := by
  rw [norm_div]
  have h : (Real.exp (-(2 * Real.pi / t) * (r-l)) / ‖e a‖) / (‖e x‖ / ‖e a‖) =
      Real.exp (-(2 * Real.pi / t) * (r-l)) / ‖e x‖ := by
    field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hx]
  rw [h]
  exact prop52_normalized_model_inner_radius B u e x l r t hnorm

theorem prop52_normalized_relative_outer_radius
    {M : Type*} [TopologicalSpace M] (B : TopologicalSpace.Opens M)
    (u : M → ℝ) (e : OpenPartialHomeomorph B ℂ) (a x : B) (l t : ℝ)
    (ha : e a ≠ 0) (hx : e x ≠ 0)
    (hnorm : ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u x - l))) :
    (1 / ‖e a‖) / ‖e x / e a‖ = Real.exp ((2 * Real.pi / t) * (u x - l)) := by
  rw [norm_div]
  have h : (1 / ‖e a‖) / (‖e x‖ / ‖e a‖) = 1 / ‖e x‖ := by
    field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hx]
  rw [h]
  exact prop52_normalized_model_outer_radius B u e x l t hnorm

/-- The checked uniform harmonic margins give both relative source-end
limits uniformly, in the exact exponential form used by the moving kernel. -/
theorem prop52_uniform_exponential_radial_depth_limits
    {α : Type*} (K : Set α) (q : ℕ → α → ℝ) (t : ℕ → ℝ) (l r δ : ℝ)
    (hδ : 0 < δ) (ht : Tendsto t atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < t n)
    (hmargins : ∀ᶠ n in atTop, ∀ x ∈ K, l + δ ≤ q n x ∧ q n x ≤ r - δ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K,
      Real.exp (-(2 * Real.pi / t n) * (r - q n x)) < ε) ∧
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      M < Real.exp ((2 * Real.pi / t n) * (q n x - l))) := by
  have hdepth := prop52_uniform_radial_depths_tendsto_atTop K q t l r δ hδ ht hpos hmargins
  constructor
  · intro ε hε
    filter_upwards [hdepth (-Real.log ε)] with n hn
    intro x hx
    rw [← Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    have h := (hn x hx).2
    linarith
  · intro M
    filter_upwards [hdepth (Real.log (max M 1))] with n hn
    intro x hx
    have he : max M 1 < Real.exp ((2 * Real.pi / t n) * (q n x-l)) := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      exact Real.exp_lt_exp.mpr (hn x hx).1
    exact (le_max_left _ _).trans_lt he
end MCWDClassification
