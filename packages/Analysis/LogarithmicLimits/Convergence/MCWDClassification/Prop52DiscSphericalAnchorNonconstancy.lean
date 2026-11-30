module
public import MCWDClassification.Prop52SphericalConstantChartAdapters
public import MCWDClassification.Prop52DiscConstantAnchorExclusion

@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The actual two-sided shrinking anchor excludes ALL constant spherical
limits of the zero-fixed eventually univalent disc maps. No nonconstancy or
normalization of a limiting map is assumed. -/
theorem prop52_nonconstant_disc_spherical_limit_with_anchor
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 1)) (h0 : ∀ n, f n 0 = 0)
    (hi : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, InjOn (f n) (ball 0 r))
    (ha : Tendsto a atTop (𝓝 0))
    (hanchor : ∀ᶠ n in atTop, 0 < t n ∧ A*t n ≤ ‖a n‖ ∧ ‖a n‖ ≤ B*t n ∧ ‖f n (a n)‖ = t n)
    (g : C(((ball (0 : ℂ) 1 \ {0}) : Set ℂ), ℂ̂))
    (hconv : TendstoLocallyUniformly
      (fun n (z : ((ball (0 : ℂ) 1 \ {0}) : Set ℂ)) => ((f n z : ℂ) : ℂ̂)) g atTop) :
    ∀ p : ℂ̂, ¬ ∀ z, g z = p := by
  let U : Set ℂ := ball 0 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  let R : ℝ := 1/2
  have hR : 0 < R := by norm_num [R]
  have hR1 : R < 1 := by norm_num [R]
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (closedBall 0 R) :=
    .of_forall fun n => (hf n).mono (closedBall_subset_ball hR1)
  have hinj : ∀ᶠ n in atTop, InjOn (f n) (closedBall 0 R) := by
    filter_upwards [hi (3/4) (by norm_num) (by norm_num)] with n hn
    exact hn.mono (closedBall_subset_ball (by norm_num [R]))
  have hzero : ∀ᶠ n in atTop, f n 0 = 0 := .of_forall h0
  have hmem : ∀ᶠ n in atTop, a n ∈ closedBall 0 R := ha.eventually (closedBall_mem_nhds 0 hR)
  have hcircle : sphere (0 : ℂ) R ⊆ U := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    refine ⟨mem_ball_zero_iff.mpr (hn.trans_lt hR1),?_⟩
    intro heq
    have hz0 : z = 0 := heq
    rw [hz0,norm_zero] at hn
    exact hR.ne' hn.symm
  intro p hp
  have hconst : TendstoLocallyUniformlyOn (fun n z => ((f n z : ℂ) : ℂ̂)) (fun _ => p) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact hconv.congr_right hp
  cases p with
  | coe b =>
    have hc := prop52_finite_constant_spherical_limit_chart hU f b hconst
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere 0 R)).mp (hc.mono hcircle)
    have hb := prop52_constant_circle_limit_eq_zero f R hR b hdiff hzero hu
    rw [hb] at hu
    apply prop52_zero_circle_limit_forbidden_by_upper_anchor f a t R B hR hB hdiff hzero ?_ hu
    filter_upwards [hanchor,hmem] with n hn hm
    exact ⟨hn.1,hm,hn.2.2.1,hn.2.2.2⟩
  | infty =>
    have hc := prop52_infinite_constant_spherical_limit_reciprocal hU f hconst
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere 0 R)).mp (hc.mono hcircle)
    apply prop52_reciprocal_circle_limit_forbidden_by_lower_anchor f a t R A hR hA hdiff hinj hzero ?_ hu
    filter_upwards [hanchor,hmem] with n hn hm
    exact ⟨hn.1,hm,hn.2.1,hn.2.2.2⟩
end MCWDClassification
