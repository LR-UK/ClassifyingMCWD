module
public import MCWDClassification.Prop52ReflectedFamilyTransport
public import MCWDClassification.Prop52PositiveActualPeriods

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Apply the DERIVED reflection choice to the actual varying strip
family. Its limiting imaginary part is the SAME retained harmonic ratio;
full images and the SAME actual deck translation action are retained. -/
theorem prop52_actual_harmonic_normalized_strip_family
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ (f : ℕ → ℂ → ℂ) (f₀ : unitDisc → ℂ) (t : ℕ → ℝ),
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v) f₀ atTop ∧
      (∀ v : unitDisc, (f₀ v).im = (c v).im / (c discZero).im - 1) ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, t n ≠ 0 ∧ ∀ v : unitDisc,
        f n ((γ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨a, b, hpair, ha, hb, hf, hconv, t, ht, hshift⟩ :=
    A.prop52_actual_hyperbolic_full_strip_coordinate_convergence hgeom σ hσ p q hpq hfixed γ hne hγ
  let x (n : ℕ) := (boundaryCayley (a n) (b n : ℂ)).re
  let y := (boundaryCayley p (q : ℂ)).re
  let f (n : ℕ) (v : ℂ) := (boundaryStrip (a n) (x n) v - boundaryStrip (a n) (x n) 0) /
    ((boundaryStrip (a n) (x n) 0).im : ℂ)
  let f₀ (v : unitDisc) := (boundaryStrip p y v - boundaryStrip p y 0) /
    ((boundaryStrip p y 0).im : ℂ)
  let B (n : ℕ) := Real.pi / (boundaryStrip (a n) (x n) 0).im - 1
  let B₀ := Real.pi / (boundaryStrip p y 0).im - 1
  have hB (n : ℕ) : 0 < B n := (prop52_normalized_strip_explicit_height (a n) (x n)).1
  have hB₀ : 0 < B₀ := (prop52_normalized_strip_explicit_height p y).1
  have hx : Tendsto x atTop (𝓝 y) := prop52_cayley_boundary_centres_tendsto ha hb hpq
  have hBt : Tendsto B atTop (𝓝 B₀) := prop52_strip_upper_heights_tendsto ha hx
  obtain hmatch | hmatch := A.prop52_retained_normalized_strip_height_match hc hgeom σ hσ p q hpq hfixed
  · refine ⟨f, f₀, t, hf, hconv, ?_, ht, hshift⟩
    intro v
    rw [show (f₀ v).im = (boundaryStrip p y v).im / (boundaryStrip p y 0).im - 1 from
      prop52_normalized_strip_im p y v]
    exact hmatch v
  · let g (n : ℕ) (v : ℂ) := -f n v / (B n : ℂ)
    let g₀ (v : unitDisc) := -f₀ v / (B₀ : ℂ)
    let s (n : ℕ) := -t n / B n
    refine ⟨g, g₀, s, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      have him : f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < B n} :=
        (prop52_normalized_strip_explicit_height (a n) (x n)).2
      obtain ⟨hga, hgi, hgz, hgm⟩ := prop52_reflected_full_strip_geometry (f n) (B n) (hB n)
        (hf n).1 (hf n).2.1 (hf n).2.2.1 him
      exact ⟨hga, hgi, hgz, 1 / B n, div_pos zero_lt_one (hB n), hgm⟩
    · exact prop52_reflected_strip_coordinates_tendsto ha hx
    · intro v
      rw [show (g₀ v).im = (Real.pi - (boundaryStrip p y v).im) /
          (Real.pi - (boundaryStrip p y 0).im) - 1 from
        prop52_reflected_normalized_strip_im p y v]
      exact hmatch v
    · have h := ht.neg.div hBt hB₀.ne'
      change Tendsto s atTop (𝓝 (-0 / B₀)) at h
      simpa only [neg_zero, zero_div] using h
    · filter_upwards [hshift] with n hn
      refine ⟨div_ne_zero (neg_ne_zero.mpr hn.1) (hB n).ne', ?_⟩
      intro v
      change -f n ((γ n).val.val v) / (B n : ℂ) = -f n v / (B n : ℂ) + ((-t n / B n : ℝ) : ℂ)
      have hperiod : f n ((γ n).val.val v) = f n v + (t n : ℂ) := hn.2 v
      rw [hperiod]
      push_cast
      ring

/-- The actual harmonic-normalised full strip family has positive late
periods after choosing each minimizing generator or its inverse. This
choice preserves origin displacement exactly and hence preserves minimality. -/
theorem prop52_actual_positive_harmonic_strip_family
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ (δ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
      (f : ℕ → ℂ → ℂ) (f₀ : unitDisc → ℂ) (t : ℕ → ℝ),
      (∀ n, δ n = γ n ∨ δ n = (γ n)⁻¹) ∧ (∀ n, δ n ≠ 1) ∧
      Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n, ‖((δ n).val.val discZero : ℂ)‖ = ‖((γ n).val.val discZero : ℂ)‖) ∧
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v) f₀ atTop ∧
      (∀ v : unitDisc, (f₀ v).im = (c v).im / (c discZero).im - 1) ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < t n ∧ ∀ v : unitDisc,
        f n ((δ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨f, f₀, t, hf, hconv, hmatch, ht, hshift⟩ :=
    A.prop52_actual_harmonic_normalized_strip_family hc hgeom σ hσ p q hpq hfixed γ hne hγ
  obtain ⟨δ, hδchoice, hδne, hδlim, hδnorm, htpos, hshiftpos⟩ :=
    prop52_orient_same_actual_coordinate_periods P A.cutoff γ hne hγ f t ht hshift
  exact ⟨δ, f, f₀, fun n => |t n|, hδchoice, hδne, hδlim, hδnorm,
    hf, hconv, hmatch, htpos, hshiftpos⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
