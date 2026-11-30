module
public import MCWDClassification.RegionTranslationPeriod
public import MCWDClassification.NearIdentityIntertwiningLimits

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- The positive period of a lifted region is no larger than the shift
of any of its nonidentity stabilizer elements. -/
theorem region_period_le_abs_parameter
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V) (hq : InjOn q V)
    (t : ℝ) (ht : 0 < t)
    (hp : ∀ b ∈ V, ∀ c ∈ V, p.projection b = p.projection c ↔
      ∃ n : ℤ, q c = q b + ((n • t : ℝ) : ℂ))
    (γ : discRegionStabilizer p V) (hne : γ ≠ 1) :
    t ≤ |regionTranslationParameter p V q a γ| := by
  have hga : γ.val.val.val a ∈ V :=
    (show γ.val.val.val '' V = V from γ.property).subset (mem_image_of_mem γ.val.val.val ha)
  obtain ⟨n, hn⟩ := (hp a ha _ hga).mp (γ.val.property a).symm
  have hn0 : n ≠ 0 := by
    intro hz
    have he : γ.val.val.val a = a := hq hga ha (by
      simpa only [hz, zero_smul, Complex.ofReal_zero, add_zero] using hn)
    apply hne
    apply Subtype.ext
    exact discDeckGroup_eval_injective p a (by simpa using he)
  have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hncase : n ≤ -1 ∨ 1 ≤ n := by omega
    rcases hncase with hneg | hpos
    · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hneg
      rw [abs_of_nonpos (by linarith : (n : ℝ) ≤ 0)]
      linarith
    · have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
      exact hnr
  have hparam : regionTranslationParameter p V q a γ = n • t := by
    unfold regionTranslationParameter
    rw [hn]
    simp
  rw [hparam, zsmul_eq_mul, abs_mul, abs_of_pos ht]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnabs ht.le

/-- Moving locally uniformly convergent coordinates and deck elements
approaching identity give shifts tending to zero at a fixed base point. -/
theorem moving_coordinate_shift_tendsto_zero
    (q : ℕ → unitDisc → ℂ) (Q : unitDisc → ℂ)
    (hq : TendstoLocallyUniformly q Q atTop) (a : unitDisc) (hQ : ContinuousAt Q a)
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1)) :
    Tendsto (fun n => (q n ((e n).val a) - q n a).re) atTop (𝓝 0) := by
  have hea : Tendsto (fun n => (e n).val a) atTop (𝓝 a) :=
    (continuous_discAut_eval a).continuousAt.tendsto.comp he
  have hmove := locallyUniform_tendsto_moving_point q Q hq _ a hea hQ
  have hbase := locallyUniform_tendsto_moving_point q Q hq (fun _ => a) a tendsto_const_nhds hQ
  have hd : Tendsto (fun n => q n ((e n).val a) - q n a) atTop (𝓝 (0 : ℂ)) := by
    simpa only [sub_self] using hmove.sub hbase
  simpa only [Function.comp_def, Complex.zero_re] using (Complex.continuous_re.tendsto (0 : ℂ)).comp hd

/-- Actual region periods tend to zero when a nonidentity stabilizer
sequence approaches identity in locally convergent coordinates. -/
theorem region_periods_tendsto_zero
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace ℂ (M n)]
    [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (V : ℕ → Set unitDisc)
    (q : ℕ → unitDisc → ℂ) (Q : unitDisc → ℂ)
    (hlim : TendstoLocallyUniformly q Q atTop) (a : unitDisc) (hQ : ContinuousAt Q a)
    (ha : ∀ᶠ n in atTop, a ∈ V n) (hi : ∀ᶠ n in atTop, InjOn (q n) (V n))
    (t : ℕ → ℝ) (ht : ∀ᶠ n in atTop, 0 < t n)
    (hp : ∀ᶠ n in atTop, ∀ b ∈ V n, ∀ c ∈ V n,
      (p n).projection b = (p n).projection c ↔
        ∃ k : ℤ, q n c = q n b + ((k • t n : ℝ) : ℂ))
    (γ : ∀ n, discRegionStabilizer (p n) (V n))
    (hγ : Tendsto (fun n => (γ n).val.val) atTop (𝓝 1))
    (hne : ∀ᶠ n in atTop, γ n ≠ 1) : Tendsto t atTop (𝓝 0) := by
  have hparam := (moving_coordinate_shift_tendsto_zero q Q hlim a hQ _ hγ).abs
  have hbound : ∀ᶠ n in atTop, t n ≤ |regionTranslationParameter (p n) (V n) (q n) a (γ n)| := by
    filter_upwards [ha, hi, ht, hp, hne] with n han hin htn hpn hnen
    exact region_period_le_abs_parameter (p n) (V n) (q n) a han hin (t n) htn hpn (γ n) hnen
  exact squeeze_zero' (ht.mono (fun _ h => h.le)) hbound (by simpa [regionTranslationParameter] using hparam)

end MCWDClassification
