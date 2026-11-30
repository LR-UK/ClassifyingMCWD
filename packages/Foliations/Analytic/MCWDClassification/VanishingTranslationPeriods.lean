module
public import MCWDClassification.StripQuotientModulus
public import MCWDClassification.TranslationTopology

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A positive covering period is bounded by the magnitude of the translation
parameter of every nonidentity deck transformation. -/
theorem covering_period_le_abs_parameter
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (φ : ℂ → ℂ) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (t : ℝ) (ht : 0 < t)
    (hp : ∀ a b : unitDisc, p.projection a = p.projection b ↔
      ∃ n : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((n • t : ℝ) : ℂ))
    (γ : discDeckGroup p) (hγ : γ ≠ 1) :
    t ≤ |translationParameter φ γ.val| := by
  obtain ⟨n, hn⟩ := (hp discZero (γ.val.val discZero)).mp (γ.property discZero).symm
  have hn0 : n ≠ 0 := by
    intro hzero
    have heq : φ (γ.val.val discZero : ℂ) = φ (discZero : ℂ) := by
      simpa only [hzero, zero_smul, Complex.ofReal_zero, add_zero] using hn
    exact discDeckGroup_fixed_point_free p γ hγ discZero
      (Subtype.ext (hinj (γ.val.val discZero).property discZero.property heq))
  have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hncase : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hncase with hnneg | hnpos
    · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hnneg
      rw [abs_of_nonpos (by linarith : (n : ℝ) ≤ 0)]
      linarith
    · have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
      exact hnr
  have hparam : translationParameter φ γ.val = n • t := by
    unfold translationParameter
    rw [hn]
    simp
  rw [hparam, zsmul_eq_mul, abs_mul, abs_of_pos ht]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnabs ht.le

/-- Evaluating a fixed continuous translation coordinate sends automorphisms
converging to the identity to parameters converging to zero. -/
theorem translationParameter_tendsto_zero
    (φ : ℂ → ℂ) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (γ : ℕ → DiscAut) (hγ : Tendsto γ atTop (𝓝 1)) :
    Tendsto (fun n => translationParameter φ (γ n)) atTop (𝓝 0) := by
  have h := (continuous_translationParameter φ hφ).continuousAt.tendsto.comp hγ
  have hzero : translationParameter φ 1 = 0 := by simp [translationParameter]
  simpa only [hzero, Function.comp_def] using h

/-- Actual covering periods tend to zero in a common translation coordinate
when the deck groups supply nonidentity elements converging to the identity. -/
theorem covering_periods_tendsto_zero
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace ℂ (M n)]
    [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hinj : InjOn φ (ball (0 : ℂ) 1))
    (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hp : ∀ᶠ n in atTop, ∀ a b : unitDisc, (p n).projection a = (p n).projection b ↔
      ∃ k : ℤ, φ (b : ℂ) = φ (a : ℂ) + ((k • t n : ℝ) : ℂ))
    (γ : ∀ n, discDeckGroup (p n))
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, γ n ≠ 1) : Tendsto t atTop (𝓝 0) := by
  have hparam := (translationParameter_tendsto_zero φ hφ (fun n => (γ n).val) hγ).abs
  have hbound : ∀ᶠ n in atTop, t n ≤ |translationParameter φ (γ n).val| := by
    filter_upwards [ht, hp, hne] with n htn hpn hnen
    exact covering_period_le_abs_parameter (p n) φ hinj (t n) htn hpn (γ n) hnen
  exact squeeze_zero' (ht.mono (fun _ h => h.le)) hbound (by simpa using hparam)
end MCWDClassification
