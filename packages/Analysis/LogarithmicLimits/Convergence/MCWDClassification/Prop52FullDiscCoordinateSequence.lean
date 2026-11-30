module
public import MCWDClassification.Prop52NormalizedDeckCoordinates
public import MCWDClassification.Prop52NormalizedCoordinatePeriods
public import MCWDClassification.Prop52MinimizingDeckReturns
public import MCWDClassification.DiscAutomorphismClassification

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
set_option backward.isDefEq.respectTransparency false

/-- Inversion preserves the origin displacement, so the sign choice of a
primitive or minimizing deck return does not lose the minimum condition. -/
theorem prop52_norm_inverse_at_zero (e : DiscAut) :
    ‖(e⁻¹.val discZero : ℂ)‖ = ‖(e.val discZero : ℂ)‖ := by
  change ‖(e.val.symm discZero : ℂ)‖ = ‖(e.val discZero : ℂ)‖
  obtain ⟨u, hform⟩ := discAut_standard_form e
  have h := congrArg norm (hform discZero)
  simpa only [discZero, zero_sub, mul_zero, sub_zero, div_one,
    norm_mul, Circle.norm_coe, one_mul, norm_neg] using h.symm

namespace PreferredDiscLift.AnnularCoordinateData

/-- Actual minimizing deck returns admit the full-disc normalised strip
or half-plane coordinates in Proposition 5.2, and their nonzero signed
translation parameters tend to zero. All coordinates and parameters are
constructed; their convergence to the retained limiting harmonic
coordinate remains a separate kernel/normalisation obligation. -/
theorem prop52_exists_minimizing_full_disc_coordinate_sequence
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)),
      (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
      (∀ n (δ : discDeckGroup (P.cover (n + A.cutoff))), δ ≠ 1 →
        ‖((γ n).val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖) ∧
      ∃ (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
        (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧
          f n 0 = 0 ∧
          ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
            ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
              {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
          t n ≠ 0 ∧ ∀ a : unitDisc, f n ((γ n).val.val a : ℂ) = f n a + (t n : ℂ)) ∧
        Tendsto t atTop (𝓝 0) := by
  obtain ⟨γ, hne, hγ, hmin⟩ := A.prop52_exists_minimizing_small_deck_returns
  have hcoord (n : ℕ) := prop52_exists_normalized_deck_coordinate
    (P.cover (n + A.cutoff)) (γ n) (hne n)
  choose f hf hi hzero hmodel t htn hshift using hcoord
  have hlower (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : -1 ≤ (f n w).im := by
    have himage : f n w ∈ f n '' ball (0 : ℂ) 1 := mem_image_of_mem (f n) hw
    rcases hmodel n with heq | ⟨height, _, heq⟩
    · rw [heq] at himage
      exact himage.le
    · rw [heq] at himage
      exact himage.1.le
  have ht : Tendsto t atTop (𝓝 0) :=
    prop52_normalized_full_disc_periods_tendsto_zero f (fun n => (hf n).differentiableOn)
      hzero hlower (fun n => (γ n).val) hγ t (fun n => by
        simpa only [show (discZero : ℂ) = 0 from rfl, hzero n, zero_add] using hshift n discZero)
  exact ⟨γ, hne, hγ, hmin, f, t,
    fun n => ⟨hf n, hi n, hzero n, hmodel n, htn n, hshift n⟩, ht⟩

/-- Orient the actual minimizing returns by positive translation. Both
the minimum displacement and convergence to identity survive this choice.
The normalised global coordinate domains remain the same full strips or
half-planes, with positive periods tending to zero. -/
theorem prop52_exists_oriented_minimizing_full_disc_coordinates
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)),
      (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
      (∀ n (δ : discDeckGroup (P.cover (n + A.cutoff))), δ ≠ 1 →
        ‖((γ n).val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖) ∧
      ∃ (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
        (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧
          f n 0 = 0 ∧
          ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
            ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
              {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
          0 < t n ∧ ∀ a : unitDisc, f n ((γ n).val.val a : ℂ) = f n a + (t n : ℂ)) ∧
        Tendsto t atTop (𝓝 0) := by
  classical
  obtain ⟨e, hne, he, hmin, f, s, hf, hs⟩ := A.prop52_exists_minimizing_full_disc_coordinate_sequence
  let γ (n : ℕ) : discDeckGroup (P.cover (n + A.cutoff)) :=
    if 0 ≤ s n then e n else (e n)⁻¹
  have hγlim : Tendsto (fun n => (γ n).val) atTop (𝓝 1) := by
    rw [tendsto_def]
    intro S hS
    have heinv : Tendsto (fun n => ((e n).val)⁻¹) atTop (𝓝 1) := by simpa using he.inv
    filter_upwards [he.eventually hS, heinv.eventually hS] with n hn hi
    change (γ n).val ∈ S
    by_cases hsn : 0 ≤ s n
    · rw [show γ n = e n from ite_eq_left hsn]
      exact hn
    · rw [show γ n = (e n)⁻¹ from ite_eq_right hsn]
      exact hi
  refine ⟨γ, ?_, hγlim, ?_, f, fun n => |s n|, ?_, by simpa using hs.abs⟩
  · intro n
    by_cases hsn : 0 ≤ s n
    · simpa only [γ, ite_eq_left hsn] using hne n
    · simpa only [γ, ite_eq_right hsn, inv_ne_one] using hne n
  · intro n δ hδ
    by_cases hsn : 0 ≤ s n
    · simpa only [γ, ite_eq_left hsn] using hmin n δ hδ
    · rw [show γ n = (e n)⁻¹ from ite_eq_right hsn]
      change ‖(((e n).val)⁻¹.val discZero : ℂ)‖ ≤ _
      rw [prop52_norm_inverse_at_zero]
      exact hmin n δ hδ
  · intro n
    refine ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1, (hf n).2.2.2.1,
      abs_pos.mpr (hf n).2.2.2.2.1, ?_⟩
    intro a
    by_cases hsn : 0 ≤ s n
    · simpa only [γ, ite_eq_left hsn, abs_of_nonneg hsn] using (hf n).2.2.2.2.2 a
    · have h := (hf n).2.2.2.2.2 (((e n)⁻¹).val.val a)
      have hi : (e n).val.val (((e n)⁻¹).val.val a) = a := (e n).val.val.apply_symm_apply a
      rw [hi] at h
      have hsub := eq_sub_of_add_eq h.symm
      simpa only [γ, ite_eq_right hsn, abs_of_neg (lt_of_not_ge hsn),
        Complex.ofReal_neg, sub_eq_add_neg] using hsub

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification