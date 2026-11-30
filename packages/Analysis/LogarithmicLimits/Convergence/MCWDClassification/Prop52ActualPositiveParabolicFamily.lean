module
public import MCWDClassification.Prop52ActualParabolicFullCoordinates
public import MCWDClassification.Prop52RetainedHalfPlaneComparison
public import MCWDClassification.Prop52PositiveActualPeriods

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Actual parabolic full coordinates with the SAME retained harmonic
normalisation and positive late periods, preserving minimizing displacement. -/
theorem prop52_actual_positive_harmonic_parabolic_family
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : Circle)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ (δ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
      (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
      (∀ n, δ n = γ n ∨ δ n = (γ n)⁻¹) ∧ (∀ n, δ n ≠ 1) ∧
      Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n, ‖((δ n).val.val discZero : ℂ)‖ = ‖((γ n).val.val discZero : ℂ)‖) ∧
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
          ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
            {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
        (fun v : unitDisc => boundaryCayley p v - Complex.I) atTop ∧
      (∀ v : unitDisc, (boundaryCayley p v - Complex.I).im = (c v).im / (c discZero).im - 1) ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < t n ∧ ∀ v : unitDisc,
        f n ((δ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨f, t, hf, hconv, ht, hshift⟩ :=
    A.prop52_actual_parabolic_full_coordinate_family hgeom σ hσ p hfixed γ hne hγ
  obtain ⟨δ, hδchoice, hδne, hδlim, hδnorm, htpos, hshiftpos⟩ :=
    prop52_orient_same_actual_coordinate_periods P A.cutoff γ hne hγ f t ht hshift
  exact ⟨δ, f, fun n => |t n|, hδchoice, hδne, hδlim, hδnorm, hf, hconv,
    A.prop52_retained_normalized_halfPlane_height_match hc hgeom σ hσ p hfixed, htpos, hshiftpos⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
