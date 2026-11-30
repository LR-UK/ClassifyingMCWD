module
public import MCWDClassification.Prop52MovingAnnularImageKernel

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The moving-point image kernel is uniform over any marked family with
uniform two-sided radial depths. This converts the already checked compact
harmonic margins into a genuine varying-target full-circle conclusion. -/
theorem prop52_uniform_full_circles_at_deep_annular_points
    {α : Type*} (K : Set α) (f : ℕ → ℂ → ℂ) (r R : ℕ → ℝ)
    (p : ℕ → α → ℂ) (hr : ∀ n, 0 < r n)
    (hp : ∀ n x, x ∈ K → r n < ‖p n x‖ ∧ ‖p n x‖ < R n)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (hdepth₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, r n / ‖p n x‖ < ε)
    (hdepth₂ : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K, M < R n / ‖p n x‖)
    (hsep : ∀ᶠ n in atTop, ∀ x ∈ K, (0 : ℂ) ∈ TauCeti.filledHull
      (f n '' sphere (0 : ℂ) ‖p n x‖)) :
    ∀ᶠ n in atTop, ∀ x ∈ K, {w : ℂ | ‖w‖ = ‖f n (p n x)‖} ⊆
      f n '' {z | r n < ‖z‖ ∧ ‖z‖ < R n} := by
  classical
  by_contra hh
  have hbad : ∃ᶠ n in atTop, ¬ ∀ x ∈ K,
      {w : ℂ | ‖w‖ = ‖f n (p n x)‖} ⊆ f n '' {z | r n < ‖z‖ ∧ ‖z‖ < R n} := by
    simpa only [Filter.Frequently, not_not] using hh
  obtain ⟨φ, hφ, hfail⟩ := extraction_of_frequently_atTop hbad
  have hchoice (n : ℕ) : ∃ x ∈ K,
      ¬ {w : ℂ | ‖w‖ = ‖f (φ n) (p (φ n) x)‖} ⊆
        f (φ n) '' {z | r (φ n) < ‖z‖ ∧ ‖z‖ < R (φ n)} := by
    simpa only [not_forall, not_imp, exists_prop] using hfail n
  choose x hx hfx using hchoice
  have hd₁ : Tendsto (fun n => r (φ n) / ‖p (φ n) (x n)‖) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact .of_forall fun n => ha.trans_le
        (div_nonneg (hr (φ n)).le (norm_nonneg _))
    · intro ε hε
      filter_upwards [hφ.tendsto_atTop.eventually (hdepth₁ ε hε)] with n hn
      exact hn (x n) (hx n)
  have hd₂ : Tendsto (fun n => R (φ n) / ‖p (φ n) (x n)‖) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [hφ.tendsto_atTop.eventually (hdepth₂ M)] with n hn
    exact (hn (x n) (hx n)).le
  have hsep' : ∀ᶠ n in atTop, (0 : ℂ) ∈ TauCeti.filledHull
      (f (φ n) '' sphere (0 : ℂ) ‖p (φ n) (x n)‖) := by
    filter_upwards [hφ.tendsto_atTop.eventually hsep] with n hn
    exact hn (x n) (hx n)
  have hend := prop52_eventually_full_circle_at_deep_annular_points
    (fun n => f (φ n)) (fun n => r (φ n)) (fun n => R (φ n))
    (fun n => p (φ n) (x n)) (fun n => hr (φ n))
    (fun n => hp (φ n) (x n) (hx n)) (fun n => hf (φ n))
    (fun n => hi (φ n)) (fun n => hne (φ n)) hd₁ hd₂ hsep'
  obtain ⟨n, hn⟩ := hend.exists
  exact hfx n hn
end MCWDClassification

