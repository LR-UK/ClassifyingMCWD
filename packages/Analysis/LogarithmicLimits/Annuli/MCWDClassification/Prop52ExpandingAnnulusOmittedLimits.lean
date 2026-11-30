module
public import MCWDClassification.Prop52ExpandingAnnulusCompactness

/-! Omitted values of an expanding-annulus limit, using the existing
entire spherical Hurwitz theorem after pullback by the exponential map. -/
@[expose] public section
open Set Filter Metric Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- Every bounded exponential image eventually lies inside the expanding
annular domains. -/
theorem eventually_exp_ball_mem_expanding_annuli
    (r a b R : ℕ → ℝ) (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (T : ℝ) : ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) T,
      r n < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < R n := by
  filter_upwards [(tendsto_order.mp hat).2 (Real.exp (-T)) (Real.exp_pos _),
    hbt.eventually (eventually_gt_atTop (Real.exp T))] with n hn hn' z hz
  have hzN : ‖z‖ < T := by simpa only [mem_ball, dist_zero_right] using hz
  have hre : -T < z.re ∧ z.re < T := by
    have hh := Complex.abs_re_le_norm z
    constructor
    · linarith [neg_abs_le z.re]
    · linarith [le_abs_self z.re]
  rw [Complex.norm_exp]
  exact ⟨(hr n).trans (hn.trans (Real.exp_lt_exp.mpr hre.1)),
    (Real.exp_lt_exp.mpr hre.2).trans (hn'.trans (hR n))⟩

/-- A nonconstant spherical limit of nonvanishing maps on expanding
annuli remains finite and nonvanishing at every point of the punctured
plane. The conclusion is proved by Hurwitz, not assumed in classification. -/
theorem finite_nonzero_limit_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (g : C(({0}ᶜ : Set ℂ), ℂ̂))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : ℂ̂)) g atTop)
    (hnc : ∀ p : ℂ̂, ¬ ∀ z, g z = p) :
    ∀ z, g z ≠ ((0 : ℂ) : ℂ̂) ∧ g z ≠ ∞ := by
  let E : ℂ → ({0}ᶜ : Set ℂ) := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hE : Continuous E := Complex.continuous_exp.subtype_mk _
  have hG : Continuous (g ∘ E) := g.continuous.comp hE
  have hCE : TendstoLocallyUniformlyOn
      (fun n z => ((f n (Complex.exp z) : ℂ) : ℂ̂)) (g ∘ E) atTop univ :=
    (hconv.comp E hE).tendstoLocallyUniformlyOn
  have hnot (p : ℂ̂) : ¬ ∀ z, (g ∘ E) z = p := by
    intro hp
    apply hnc p
    intro z
    have he : E (Complex.log z) = z := by
      apply Subtype.ext
      exact Complex.exp_log z.2
    simpa only [Function.comp_apply, he] using hp (Complex.log z)
  have hev : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      SphereHolomorphicOn (fun z => ((f n (Complex.exp z) : ℂ) : ℂ̂)) (ball 0 T) ∧
      ∀ z ∈ ball 0 T, ((f n (Complex.exp z) : ℂ) : ℂ̂) ≠ ((0 : ℂ) : ℂ̂) ∧
        ((f n (Complex.exp z) : ℂ) : ℂ̂) ≠ ∞ := by
    intro T _
    filter_upwards [eventually_exp_ball_mem_expanding_annuli r a b R hr hR hat hbt T]
      with n hn
    refine ⟨((hf n).comp Complex.differentiable_exp.differentiableOn hn).sphereHolomorphicOn
      isOpen_ball, ?_⟩
    intro z hz
    exact ⟨by simpa using hne n _ (hn z hz).1 (hn z hz).2, OnePoint.coe_ne_infty _⟩
  have h0 := (spherical_hurwitz_finite hG hCE (v := 0)
    (fun T hT => (hev T hT).mono fun _ h => ⟨h.1, fun z hz => (h.2 z hz).1⟩)).resolve_right
      (hnot _)
  have hi := (spherical_hurwitz_infty hG hCE
    (fun T hT => (hev T hT).mono fun _ h => ⟨h.1, fun z hz => (h.2 z hz).2⟩)).resolve_right
      (hnot _)
  intro z
  have he : E (Complex.log z) = z := by
    apply Subtype.ext
    exact Complex.exp_log z.2
  exact ⟨by simpa only [Function.comp_apply, he] using h0 (Complex.log z),
    by simpa only [Function.comp_apply, he] using hi (Complex.log z)⟩

end MCWDClassification
