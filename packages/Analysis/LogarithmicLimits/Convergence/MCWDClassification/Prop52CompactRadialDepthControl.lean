module
public import MCWDClassification.Prop52ActualCompactAnnularEnclosures
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Strict limiting height margins on a compact coordinate set give one
uniform positive ACTUAL margin from both enclosing height endpoints. -/
theorem exists_uniform_compact_actual_height_margins
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target)
    (h0K : (0 : ℂ) ∈ K) (l r : ℝ)
    (hmargins : ∀ ζ ∈ K, l < (c discZero).im * (ζ.im + 1) ∧ (c discZero).im * (ζ.im + 1) < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ ζ ∈ K,
      l + δ ≤ u (n + A.cutoff) (C.fullPoint n ζ) ∧
      u (n + A.cutoff) (C.fullPoint n ζ) ≤ r - δ := by
  let f : ℂ → ℝ := fun ζ => (c discZero).im * (ζ.im + 1)
  have hf : Continuous f := continuous_const.mul (Complex.continuous_im.add continuous_const)
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hf.continuousOn
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn ⟨0, h0K⟩ hf.continuousOn
  let δ := min ((f a - l) / 3) ((r - f b) / 3)
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr (hmargins a ha).1) (by norm_num))
    (div_pos (sub_pos.mpr (hmargins b hb).2) (by norm_num))
  have hd1 : δ ≤ (f a - l) / 3 := min_le_left _ _
  have hd2 : δ ≤ (r - f b) / 3 := min_le_right _ _
  have hconv := C.fullPoint_heights_tendstoLocallyUniformlyOn hc u hu
  have huK := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp (hconv.mono hKt)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp huK) δ hδ] with n hn
  intro ζ hζ
  have hclose := hn ζ hζ
  change dist (f ζ) (u (n + A.cutoff) (C.fullPoint n ζ)) < δ at hclose
  rw [Real.dist_eq, abs_lt] at hclose
  have hlow : f a ≤ f ζ := hmin hζ
  have hhigh : f ζ ≤ f b := hmax hζ
  constructor <;> linarith
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

namespace MCWDClassification
/-- Uniform actual height margins and shrinking positive annular periods
put all points uniformly far from BOTH radial ends in logarithmic coordinates.
This is the quantitative input for the classical round-subring application. -/
theorem prop52_uniform_radial_depths_tendsto_atTop
    {α : Type*} (K : Set α) (q : ℕ → α → ℝ) (t : ℕ → ℝ) (l r δ : ℝ)
    (hδ : 0 < δ) (ht : Tendsto t atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < t n)
    (hmargins : ∀ᶠ n in atTop, ∀ x ∈ K, l + δ ≤ q n x ∧ q n x ≤ r - δ) :
    ∀ M : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      M < (2 * Real.pi / t n) * (q n x - l) ∧
      M < (2 * Real.pi / t n) * (r - q n x) := by
  have htGT : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hpos⟩
  have hcoef : Tendsto (fun n => 2 * Real.pi / t n) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp htGT).const_mul_atTop Real.two_pi_pos
  have hlarge := hcoef.const_mul_atTop hδ
  intro M
  filter_upwards [hmargins, hpos, hlarge.eventually (eventually_gt_atTop M)] with n hn htn hM
  intro x hx
  have hxmargin := hn x hx
  have hk : 0 < 2 * Real.pi / t n := div_pos Real.two_pi_pos htn
  have hleft : δ ≤ q n x - l := by linarith [hxmargin.1]
  have hright : δ ≤ r - q n x := by linarith [hxmargin.2]
  constructor
  · exact hM.trans_le (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left hleft hk.le)
  · exact hM.trans_le (by simpa only [mul_comm δ] using mul_le_mul_of_nonneg_left hright hk.le)
end MCWDClassification

