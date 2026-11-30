module
public import MCWDClassification.Prop52PositiveRealLiftNorms
public import MCWDClassification.Prop52NormalizedDeckCoordinates

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The already checked coordinate-dilation argument, exposed for ANY
pointed univalent convex disc chart. This is needed for a candidate root
of a displacement-minimizing deck map, whose coordinate is constructed
independently rather than assuming the minimizing period conclusion. -/
theorem prop52_exists_disc_dilation_in_convex_chart
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hi : InjOn f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hconv : Convex ℝ (f '' ball (0 : ℂ) 1))
    (scale : ℝ) (hscale : 0 < scale) (hscale1 : scale < 1) :
    ∃ g : unitDisc → unitDisc, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g discZero = discZero ∧
      (∀ a : unitDisc, f (g a) = (scale : ℂ) * f a) ∧
      deriv (planeExtension (fun a => (g a : ℂ))) 0 = (scale : ℂ) := by
  let e := hf.differentiableOn.toOpenPartialHomeomorph isOpen_ball hi
  let Q : ℂ → ℂ := fun w => e.symm ((scale : ℂ) * f w)
  have hψ : AnalyticOnNhd ℂ (e.symm : ℂ → ℂ) e.target := by
    apply DifferentiableOn.analyticOnNhd _ e.open_target
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_target] using
      hf.differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball hi
  have hm (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
      (scale : ℂ) * f a ∈ e.target := by
    rw [show e.target = f '' ball (0 : ℂ) 1 by
      simp only [e, DifferentiableOn.toOpenPartialHomeomorph_target]]
    simpa only [Complex.real_smul] using (hconv.starConvex ⟨0, mem_ball_self zero_lt_one, hf0⟩).smul_mem
      (mem_image_of_mem f ha) hscale.le hscale1.le
  have hQa : AnalyticOnNhd ℂ Q (ball (0 : ℂ) 1) := by
    intro a ha
    exact (hψ _ (hm a ha)).comp (f := fun w : ℂ => (scale : ℂ) * f w)
      ((analyticAt_const).mul (hf a ha))
  have hQmap (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : Q a ∈ ball (0 : ℂ) 1 := by
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_source] using e.map_target (hm a ha)
  let g : unitDisc → unitDisc := fun a => ⟨Q a, hQmap a a.property⟩
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    apply (mdifferentiable_subtypeVal_comp_iff unitDisc g).mp
    intro a
    exact (hQa a a.property).differentiableAt.mdifferentiableAt.comp a
      (mdifferentiable_subtype_val unitDisc a)
  have hrel (a : unitDisc) : f (g a) = (scale : ℂ) * f a := by
    simpa only [e, DifferentiableOn.toOpenPartialHomeomorph_coe] using e.right_inv (hm a a.property)
  have hg0 : g discZero = discZero := by
    apply Subtype.ext
    apply hi (g discZero).property discZero.property
    rw [hrel]
    change (scale : ℂ) * f 0 = f 0
    rw [hf0, mul_zero]
  have hQ0 : Q 0 = 0 := congrArg (fun a : unitDisc => (a : ℂ)) hg0
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hφd := (hf 0 h0).differentiableAt
  have hQd := (hQa 0 h0).differentiableAt
  have heq : (fun w => f (Q w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w => (scale : ℂ) * f w) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact hrel ⟨w, hw⟩
  have hprod : deriv (f) 0 * deriv Q 0 = (scale : ℂ) * deriv (f) 0 := by
    calc
      _ = deriv (fun w => f (Q w)) 0 := by
        have hφQ : DifferentiableAt ℂ (f) (Q 0) := by simpa only [hQ0] using hφd
        simpa only [Function.comp_def, hQ0] using (hφQ.hasDerivAt.comp 0 hQd.hasDerivAt).deriv.symm
      _ = deriv (fun w => (scale : ℂ) * f w) 0 := heq.deriv_eq
      _ = _ := deriv_const_mul _ hφd
  have hφne := TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn
    isOpen_ball hi h0
  have hQder : deriv Q 0 = (scale : ℂ) := mul_left_cancel₀ hφne (hprod.trans (mul_comm _ _))
  have hplane : planeExtension (fun a => (g a : ℂ)) =ᶠ[𝓝 (0 : ℂ)] Q := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact planeExtension_coe _ (⟨w, hw⟩ : unitDisc)
  exact ⟨g, hg, hg0, hrel, hplane.deriv_eq.trans hQder⟩
end MCWDClassification



