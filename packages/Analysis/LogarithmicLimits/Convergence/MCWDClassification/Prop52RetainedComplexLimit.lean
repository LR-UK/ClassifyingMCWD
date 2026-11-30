module
public import MCWDClassification.Prop52ActualFullCoordinates
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Local uniform limits of the actual plane coordinate functions are
holomorphic on the disc, reusing Mathlib's complex uniform-limit theorem. -/
theorem prop52_coordinate_limit_mdifferentiable
    (f : ℕ → ℂ → ℂ) (f₀ : unitDisc → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1))
    (hconv : TendstoLocallyUniformly (fun n (a : unitDisc) => f n a) f₀ atTop) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f₀ := by
  have hext : TendstoLocallyUniformlyOn f (planeExtension f₀) atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    change TendstoLocallyUniformly (fun n (a : unitDisc) => f n a) (fun a : unitDisc => planeExtension f₀ (a : ℂ)) atTop
    exact hconv.congr_right (fun a => (planeExtension_coe f₀ a).symm)
  have hd : DifferentiableOn ℂ (planeExtension f₀) (ball 0 1) :=
    hext.differentiableOn (Eventually.of_forall (fun n => (hf n).differentiableOn)) isOpen_ball
  have hcomp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a : unitDisc => planeExtension f₀ (a : ℂ)) := by
    intro a
    exact ((hd a a.property).differentiableAt (isOpen_ball.mem_nhds a.property)).mdifferentiableAt.comp a
      (mdifferentiable_subtype_val unitDisc a)
  have heq : (fun a : unitDisc => planeExtension f₀ (a : ℂ)) = f₀ :=
    funext (fun a => planeExtension_coe f₀ a)
  simpa only [heq] using hcomp

namespace PreferredDiscLift.AnnularCoordinateData

/-- Imaginary matching and origin0 determine the FULL complex limiting
coordinate, rather than only its harmonic height. The imaginary-constant
rigidity step is already checked in the harmonic-coordinate library. -/
theorem prop52_coordinate_limit_eq_normalized_retained
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (f : ℕ → ℂ → ℂ) (f₀ : unitDisc → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1)) (hzero : ∀ n, f n 0 = 0)
    (hconv : TendstoLocallyUniformly (fun n (a : unitDisc) => f n a) f₀ atTop)
    (hmatch : ∀ a : unitDisc, (f₀ a).im = (c a).im / (c discZero).im - 1) :
    ∀ a : unitDisc, f₀ a = (c a - c discZero) / ((c discZero).im : ℂ) := by
  let q (a : unitDisc) := (c a - c discZero) / ((c discZero).im : ℂ)
  have hpos : 0 < (c discZero).im := A.prop52_coordinate_im_pos discZero
  have hqhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := by
    have hpost : Differentiable ℂ (fun w : ℂ => (w - c discZero) * (((c discZero).im : ℂ)⁻¹)) :=
      (differentiable_id.sub_const _).mul_const _
    simpa only [q, div_eq_mul_inv, Function.comp_def] using hpost.mdifferentiable.comp hc
  have hqim (a : unitDisc) : (q a).im = (c a).im / (c discZero).im - 1 := by
    dsimp [q]
    rw [Complex.div_ofReal_im, Complex.sub_im, sub_div, div_self hpos.ne']
  have hhol := prop52_coordinate_limit_mdifferentiable f f₀ hf hconv
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a : unitDisc => f₀ a - q a) := hhol.sub hqhol
  obtain ⟨b, hb⟩ := disc_holomorphic_constant_of_im_constant (fun a => f₀ a - q a) hdiff 0 (by
    intro a
    rw [Complex.sub_im, hmatch a, hqim a, sub_self])
  have hp : Tendsto (fun n => f n (discZero : ℂ)) atTop (𝓝 (f₀ discZero)) :=
    hconv.tendstoLocallyUniformlyOn.tendsto_at (show discZero ∈ (univ : Set unitDisc) from mem_univ _)
  have hzseq : (fun n => f n (discZero : ℂ)) =ᶠ[atTop] (fun _ => (0 : ℂ)) :=
    Eventually.of_forall (fun n => hzero n)
  have hzeroLim : f₀ discZero = 0 := tendsto_nhds_unique hp (tendsto_const_nhds.congr' hzseq.symm)
  have hqzero : q discZero = 0 := by simp only [q, sub_self, zero_div]
  have hbzero : b = 0 := by
    have h := hb discZero
    rw [hzeroLim, hqzero, sub_self] at h
    exact h.symm
  intro a
  exact sub_eq_zero.mp ((hb a).trans hbzero)

/-- Actual full positive-period coordinates converge to the explicitly
normalised SAME retained complex coordinate in both branches. This is the
normalisation required for subsequent inverse/kernel constructions. -/
theorem prop52_exists_retained_normalized_full_coordinates
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut)) :
    ∃ (δ : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ),
      (∀ n, δ n ≠ 1) ∧ Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n (χ : discDeckGroup (P.cover (n + A.cutoff))), χ ≠ 1 →
        ‖((δ n).val.val discZero : ℂ)‖ ≤ ‖(χ.val.val discZero : ℂ)‖) ∧
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ((f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im}) ∨
          ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < height})) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
        (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) atTop ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < t n ∧ ∀ v : unitDisc, f n ((δ n).val.val v) = f n v + (t n : ℂ) := by
  obtain ⟨δ, f, f₀, t, hδne, hδlim, hδmin, hf, hconv, hmatch, ht, hshift⟩ :=
    A.prop52_exists_positive_harmonic_full_coordinates hc hgeom
  have heq := A.prop52_coordinate_limit_eq_normalized_retained hc f f₀
    (fun n => (hf n).1) (fun n => (hf n).2.2.1) hconv hmatch
  exact ⟨δ, f, t, hδne, hδlim, hδmin, hf, hconv.congr_right heq, ht, hshift⟩

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification


