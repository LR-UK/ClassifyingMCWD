module
public import MCWDClassification.Prop52UnivalentImageKernel
public import FunctionTheory.Analytic.PreimageStability
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Compact inverse-image stability for varying ACTUAL domains. The only new input
is eventual containment of compact subsets of the limiting domain; local
analyticity is required solely where the approximating functions are defined. -/
theorem prop52_compact_source_inverse_stability_varying_domains
    {U : Set ℂ} (hU : IsOpen U) (f : ℕ → ℂ → ℂ) (f₀ : ℂ → ℂ)
    (D : ℕ → Set ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (D n))
    (hD : ∀ L : Set ℂ, IsCompact L → L ⊆ U → ∀ᶠ n in atTop, L ⊆ D n)
    (hf₀ : AnalyticOnNhd ℂ f₀ U) (hi : InjOn f₀ U)
    (hconv : TendstoLocallyUniformlyOn f f₀ atTop U)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ K, ∃ b ∈ D n, f n b = f₀ a ∧ dist a b < ε := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · simp only [hKe, mem_empty_iff_false, false_implies, implies_true,
      eventually_const]
  obtain ⟨r, hr, htube⟩ := hK.exists_thickening_subset_open hU hKU
  let ρ := min (r / 2) (ε / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hε)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hball (a : ℂ) (ha : a ∈ K) : closedBall a ρ ⊆ U := by
    intro b hb
    exact htube (mem_thickening_iff.mpr ⟨a, ha, (mem_closedBall.mp hb).trans_lt hρr⟩)
  let S : Set (ℂ × ℂ) := K ×ˢ sphere (0 : ℂ) ρ
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 ρ)
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hKne
    exact ⟨(a, (ρ : ℂ)), ha, by simp only [mem_sphere_zero_iff_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]⟩
  let d (p : ℂ × ℂ) := ‖f₀ (p.1 + p.2) - f₀ p.1‖
  have hsum (p : ℂ × ℂ) (hp : p ∈ S) : p.1 + p.2 ∈ U := by
    apply hball p.1 hp.1
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      (mem_sphere_zero_iff_norm.mp hp.2).le
  have hdc : ContinuousOn d S := by
    exact ((hf₀.continuousOn.comp (continuous_fst.add continuous_snd).continuousOn hsum).sub
      (hf₀.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hKU hp.1))).norm
  have hdpos (p : ℂ × ℂ) (hp : p ∈ S) : 0 < d p := by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro heq
    have hz : p.2 = 0 := add_eq_left.mp (hi (hsum p hp) (hKU hp.1) heq)
    have hn := mem_sphere_zero_iff_norm.mp hp.2
    rw [hz, norm_zero] at hn
    exact hρ.ne' hn.symm
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hdc
  let μ := d p
  have hμ : 0 < μ := hdpos p hp
  let L : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall (0 : ℂ) ρ)
  have hL : IsCompact L := (hK.prod (isCompact_closedBall 0 ρ)).image
    (continuous_fst.add continuous_snd)
  have hLU : L ⊆ U := by
    rintro b ⟨⟨a, w⟩, haw, rfl⟩
    apply hball a haw.1
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using
      mem_closedBall_zero_iff.mp haw.2
  have hUconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hL).mp (hconv.mono hLU)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUconv) (μ / 3) (by positivity),
    hD L hL hLU] with n hn hLn
  intro a ha
  have hballL : closedBall a ρ ⊆ L := by
    intro b hb
    refine ⟨(a, b - a), ⟨ha, ?_⟩, by simp⟩
    simpa only [mem_closedBall_zero_iff, ← dist_eq_norm] using (mem_closedBall.mp hb)
  have hs (b : ℂ) (hb : b ∈ sphere a ρ) : μ ≤ ‖f₀ b - f₀ a‖ := by
    have hp' : (a, b - a) ∈ S := by
      refine ⟨ha, ?_⟩
      simpa only [mem_sphere_zero_iff_norm, ← dist_eq_norm] using mem_sphere.mp hb
    have hm : μ ≤ d (a, b - a) := hmin hp'
    have he : a + (b - a) = b := by ring
    simpa only [d, he] using hm
  have hc (b : ℂ) (hb : b ∈ sphere a ρ) : ‖f₀ b - f n b‖ < μ / 3 := by
    rw [← dist_eq_norm]
    apply hn b
    refine ⟨(a, b - a), ⟨ha, ?_⟩, by simp⟩
    simpa only [mem_closedBall_zero_iff, ← dist_eq_norm] using (mem_sphere.mp hb).le
  obtain ⟨b, hb, heq⟩ := FunctionTheory.exists_preimage_of_circle_bound hρ
    (hf₀.mono (hball a ha)) ((hf n).mono (hballL.trans hLn)) hs
    (show 2 * (μ / 3) < μ by linarith) hc
    (show ‖f₀ a - f₀ a‖ < μ / 3 by simpa using (show 0 < μ / 3 by positivity))
  exact ⟨b, hLn (hballL (ball_subset_closedBall hb)), heq,
    (by simpa only [dist_comm] using (mem_ball.mp hb).trans hρε)⟩

end MCWDClassification






