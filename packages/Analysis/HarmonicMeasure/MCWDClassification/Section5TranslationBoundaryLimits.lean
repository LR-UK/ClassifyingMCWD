module
public import MCWDClassification.Prop52TwoEndpointStripAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The logarithmic height tends to the lower or upper edge of the strip
when an upper-half-plane path tends to a nonzero real boundary point. The
upper-edge case uses Mathlib's one-sided argument-continuity theorem. -/
theorem log_im_tendsto_of_halfPlane_boundary
    {A : Type*} {l : Filter A} (v : A → ℂ) (b : ℂ)
    (hv : Tendsto v l (𝓝 b)) (hhalf : ∀ᶠ a in l, 0 < (v a).im)
    (hb : b.im = 0) (hb0 : b ≠ 0) :
    Tendsto (fun a => (Complex.log (v a)).im) l
      (𝓝 (if 0 < b.re then 0 else Real.pi)) := by
  have hre : b.re ≠ 0 := by
    intro h
    exact hb0 (Complex.ext h hb)
  by_cases hp : 0 < b.re
  · have harg := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).tendsto.comp hv
    have hzero : Complex.arg b = 0 := Complex.arg_eq_zero_iff.mpr ⟨hp.le, hb⟩
    simpa only [Complex.log_im, ite_eq_left hp, hzero, Function.comp_def] using harg
  · have hn : b.re < 0 := lt_of_le_of_ne (le_of_not_gt hp) hre
    have hw : Tendsto v l (𝓝[{z : ℂ | 0 ≤ z.im}] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv, hhalf.mono (fun _ h => h.le)⟩
    have harg := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hn hb).comp hw
    simpa only [Complex.log_im, ite_eq_right hp, Function.comp_def] using harg

/-- A Cayley height tends to zero at every circle boundary point other than
its pole, along any disc-valued path. -/
theorem boundaryCayley_im_tendsto_zero
    {A : Type*} {l : Filter A} (a : Circle) (v : A → ℂ) (b : Circle)
    (hb : (b : ℂ) ≠ (a : ℂ)) (hv : Tendsto v l (𝓝 (b : ℂ))) :
    Tendsto (fun x => (boundaryCayley a (v x)).im) l (𝓝 0) := by
  have hc := prop52_boundaryCayley_continuousAt_of_ne a b hb
  have hi := prop52_boundaryCayley_boundary_im_zero a b
  simpa only [hi, Function.comp_def] using
    Complex.continuous_im.continuousAt.tendsto.comp (hc.tendsto.comp hv)

/-- Away from the two strip endpoints, the normalised logarithmic height
approaches either zero or one. The half-plane-side condition comes from the
actual disc-valued path and is not an extra boundary assumption. -/
theorem boundaryStrip_normalized_im_tendsto
    {A : Type*} {l : Filter A} (a : Circle) (x : ℝ) (v : A → ℂ) (b : Circle)
    (hb : (b : ℂ) ≠ (a : ℂ))
    (hsecond : boundaryCayley a (b : ℂ) - (x : ℂ) ≠ 0)
    (hv : Tendsto v l (𝓝 (b : ℂ)))
    (hD : ∀ᶠ j in l, v j ∈ ball (0 : ℂ) 1) :
    Tendsto (fun j => (boundaryStrip a x (v j)).im / Real.pi) l
      (𝓝 (if x < (boundaryCayley a (b : ℂ)).re then 0 else 1)) := by
  have hC := (prop52_boundaryCayley_continuousAt_of_ne a b hb).tendsto.comp hv
  have hs := hC.sub_const (x : ℂ)
  have hhalf : ∀ᶠ j in l, 0 < (boundaryCayley a (v j) - (x : ℂ)).im := by
    filter_upwards [hD] with j hj
    exact boundaryCayley_sub_real_mem a x hj
  have hbim : (boundaryCayley a (b : ℂ) - (x : ℂ)).im = 0 := by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero,
      prop52_boundaryCayley_boundary_im_zero]
  have h := (log_im_tendsto_of_halfPlane_boundary
    (fun j => boundaryCayley a (v j) - (x : ℂ))
    (boundaryCayley a (b : ℂ) - (x : ℂ)) hs hhalf hbim hsecond).div_const Real.pi
  by_cases hside : x < (boundaryCayley a (b : ℂ)).re
  · have hp : 0 < (boundaryCayley a (b : ℂ) - (x : ℂ)).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr hside
    simpa only [boundaryStrip, Function.comp_def, ite_eq_left hp,
      ite_eq_left hside, zero_div] using h
  · have hp : ¬ 0 < (boundaryCayley a (b : ℂ) - (x : ℂ)).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re, sub_pos] using hside
    simpa only [boundaryStrip, Function.comp_def, ite_eq_right hp,
      ite_eq_right hside, div_self Real.pi_ne_zero] using h

end MCWDClassification

