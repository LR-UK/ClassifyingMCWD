module
public import MCWDClassification.Prop52RealFundamentalLifts
public import MCWDClassification.DiscStrictSchwarz

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- Positive contractions about0 preserve the actual normalized full
strip/half-plane. This is read from the proved full image, not assumed. -/
theorem domain_positive_dilation (C : Prop52FullCoordinateData A) (n : ℕ)
    (scale : ℝ) (hscale : 0 < scale) (hscale1 : scale ≤ 1) (w : ℂ)
    (hw : w ∈ (C.planeChart n).target) : (scale : ℂ) * w ∈ (C.planeChart n).target := by
  rw [planeChart_target] at hw ⊢
  rcases C.image n with hh | ⟨b, hb, hs⟩
  · rw [hh] at hw ⊢
    simp only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw ⊢
    have hp := mul_pos hscale (show 0 < w.im + 1 by linarith)
    nlinarith
  · rw [hs] at hw ⊢
    simp only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw ⊢
    have hp := mul_pos hscale (show 0 < w.im + 1 by linarith [hw.1])
    have hq := mul_pos hscale (show 0 < b - w.im by linarith [hw.2])
    have hr := mul_nonneg hb.le (sub_nonneg.mpr hscale1)
    constructor <;> nlinarith

/-- Pulling a positive coordinate contraction back through the actual full
chart gives a pointed holomorphic disc map with derivative exactly scale. -/
theorem exists_coordinate_dilation (C : Prop52FullCoordinateData A) (n : ℕ)
    (scale : ℝ) (hscale : 0 < scale) (hscale1 : scale < 1) :
    ∃ g : unitDisc → unitDisc, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g discZero = discZero ∧
      (∀ a : unitDisc, C.coordinate n (g a) = (scale : ℂ) * C.coordinate n a) ∧
      deriv (planeExtension (fun a => (g a : ℂ))) 0 = (scale : ℂ) := by
  let e := C.planeChart n
  let Q : ℂ → ℂ := fun w => e.symm ((scale : ℂ) * C.coordinate n w)
  have hψ : AnalyticOnNhd ℂ (e.symm : ℂ → ℂ) e.target := by
    apply DifferentiableOn.analyticOnNhd _ e.open_target
    simpa only [e, planeChart, DifferentiableOn.toOpenPartialHomeomorph_target] using
      (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (C.injective n)
  have hm (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
      (scale : ℂ) * C.coordinate n a ∈ e.target := by
    apply C.domain_positive_dilation n scale hscale hscale1.le
    rw [← planeChart_apply]
    exact e.map_source (show a ∈ e.source by simpa only [e, planeChart_source] using ha)
  have hQa : AnalyticOnNhd ℂ Q (ball (0 : ℂ) 1) := by
    intro a ha
    exact (hψ _ (hm a ha)).comp (f := fun w : ℂ => (scale : ℂ) * C.coordinate n w)
      ((analyticAt_const).mul (C.analytic n a ha))
  have hQmap (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : Q a ∈ ball (0 : ℂ) 1 := by
    simpa only [e, planeChart_source] using e.map_target (hm a ha)
  let g : unitDisc → unitDisc := fun a => ⟨Q a, hQmap a a.property⟩
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    apply (mdifferentiable_subtypeVal_comp_iff unitDisc g).mp
    intro a
    exact (hQa a a.property).differentiableAt.mdifferentiableAt.comp a
      (mdifferentiable_subtype_val unitDisc a)
  have hrel (a : unitDisc) : C.coordinate n (g a) = (scale : ℂ) * C.coordinate n a := by
    simpa only [e, planeChart_apply] using e.right_inv (hm a a.property)
  have hg0 : g discZero = discZero := by
    apply C.coordinate_disc_injective n
    change C.coordinate n (g discZero) = C.coordinate n discZero
    rw [hrel]
    change (scale : ℂ) * C.coordinate n 0 = C.coordinate n 0
    rw [C.zero n, mul_zero]
  have hQ0 : Q 0 = 0 := congrArg (fun a : unitDisc => (a : ℂ)) hg0
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hφd := (C.analytic n 0 h0).differentiableAt
  have hQd := (hQa 0 h0).differentiableAt
  have heq : (fun w => C.coordinate n (Q w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => (scale : ℂ) * C.coordinate n w) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact hrel ⟨w, hw⟩
  have hprod : deriv (C.coordinate n) 0 * deriv Q 0 = (scale : ℂ) * deriv (C.coordinate n) 0 := by
    calc
      _ = deriv (fun w => C.coordinate n (Q w)) 0 := by
        have hφQ : DifferentiableAt ℂ (C.coordinate n) (Q 0) := by simpa only [hQ0] using hφd
        simpa only [Function.comp_def, hQ0] using (hφQ.hasDerivAt.comp 0 hQd.hasDerivAt).deriv.symm
      _ = deriv (fun w => (scale : ℂ) * C.coordinate n w) 0 := heq.deriv_eq
      _ = _ := deriv_const_mul _ hφd
  have hφne := TauCeti.deriv_ne_zero_of_injOn (C.analytic n).differentiableOn
    isOpen_ball (C.injective n) h0
  have hQder : deriv Q 0 = (scale : ℂ) := mul_left_cancel₀ hφne (hprod.trans (mul_comm _ _))
  have hplane : planeExtension (fun a => (g a : ℂ)) =ᶠ[𝓝 (0 : ℂ)] Q := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact planeExtension_coe _ (⟨w, hw⟩ : unitDisc)
  exact ⟨g, hg, hg0, hrel, hplane.deriv_eq.trans hQder⟩

/-- Along the positive real axis, smaller actual full-coordinate parameter
has strictly smaller disc-origin displacement. The strictness is the existing
Schwarz equality case applied to a coordinate contraction. -/
theorem realLift_norm_strictMono_positive (C : Prop52FullCoordinateData A) (n : ℕ)
    (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    ‖(C.realLift n s : ℂ)‖ < ‖(C.realLift n t : ℂ)‖ := by
  have ht : 0 < t := hs.trans hst
  obtain ⟨g, hg, hg0, hrel, hder⟩ := C.exists_coordinate_dilation n (s / t)
    (div_pos hs ht) ((div_lt_one ht).mpr hst)
  have hgt : g (C.realLift n t) = C.realLift n s := by
    apply C.coordinate_disc_injective n
    change C.coordinate n (g (C.realLift n t)) = C.coordinate n (C.realLift n s)
    rw [hrel, realLift_coordinate, realLift_coordinate]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  have hb : C.realLift n t ≠ discZero := by
    intro he
    have h := congrArg (fun a : unitDisc => C.coordinate n a) he
    rw [realLift_coordinate] at h
    change (t : ℂ) = C.coordinate n 0 at h
    rw [C.zero n] at h
    exact ht.ne' (Complex.ofReal_eq_zero.mp h)
  have hdlt : ‖deriv (planeExtension (fun a => (g a : ℂ))) 0‖ < 1 := by
    rw [hder, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hs ht)]
    exact (div_lt_one ht).mpr hst
  simpa only [hgt] using unitDisc_norm_lt_of_deriv_norm_lt_one hg hg0 hdlt (C.realLift n t) hb

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData



