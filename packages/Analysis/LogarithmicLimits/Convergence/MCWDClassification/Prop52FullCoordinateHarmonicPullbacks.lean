module
public import MCWDClassification.Prop52VaryingCoordinateComposition
public import MCWDClassification.Prop52ActualCoreHeightControl

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- Total disc-valued inverse, with irrelevant fallback outside the actual
full coordinate domain. Its values on that domain are the actual inverse. -/
def discInverse (C : Prop52FullCoordinateData A) (n : ℕ) (ζ : ℂ) : unitDisc :=
  discMapExtension (id : unitDisc → unitDisc) ((C.planeChart n).symm ζ)

def retainedDiscInverse (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ζ : ℂ) : unitDisc :=
  discMapExtension (id : unitDisc → unitDisc) ((retainedPlaneChart A hc).symm ζ)

/-- The actual disc-valued inverse maps converge on the SAME retained full
strip/half-plane. Finite-stage domains are handled through local continuity
at the actual limiting image points, with no global-domain assumption. -/
theorem discInverse_tendstoLocallyUniformlyOn (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    TendstoLocallyUniformlyOn (fun n => C.discInverse n) (retainedDiscInverse A hc)
      atTop (retainedPlaneChart A hc).target := by
  unfold discInverse retainedDiscInverse
  apply MCWDClassification.prop52_locallyUniform_postcomposition_at_limit
    (C.inverse_tendstoLocallyUniformlyOn hc) (retainedPlaneChart A hc).continuousOn_symm
  intro ζ hζ
  have hζdisc : (retainedPlaneChart A hc).symm ζ ∈ ball (0 : ℂ) 1 := by
    simpa only [retainedPlaneChart_source] using (retainedPlaneChart A hc).map_target hζ
  exact (discMapExtension_mdifferentiableOn (id : unitDisc → unitDisc) mdifferentiable_id).continuousOn.continuousAt
    (isOpen_ball.mem_nhds hζdisc)

/-- Exact affine expression for the SAME retained complex coordinate of the
actual limiting inverse. Its imaginary part is the required height matching. -/
theorem retainedDiscInverse_coordinate
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ζ : ℂ) (hζ : ζ ∈ (retainedPlaneChart A hc).target) :
    c (retainedDiscInverse A hc ζ) = c discZero + ((c discZero).im : ℂ) * ζ := by
  have hζdisc : (retainedPlaneChart A hc).symm ζ ∈ ball (0 : ℂ) 1 := by
    simpa only [retainedPlaneChart_source] using (retainedPlaneChart A hc).map_target hζ
  let a : unitDisc := ⟨(retainedPlaneChart A hc).symm ζ, hζdisc⟩
  have heq := (retainedPlaneChart A hc).right_inv hζ
  change retainedPlaneChart A hc (a : ℂ) = ζ at heq
  rw [retainedPlaneChart_at_disc] at heq
  have hne : ((c discZero).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.prop52_coordinate_im_pos discZero).ne'
  have hm : c a - c discZero = ζ * ((c discZero).im : ℂ) := (div_eq_iff hne).mp heq
  change c (discMapExtension (id : unitDisc → unitDisc) (a : ℂ)) = _
  rw [discMapExtension_coe]
  change c a = c discZero + ((c discZero).im : ℂ) * ζ
  linear_combination hm

/-- The FULL actual harmonic pullbacks in the constructed varying full
coordinates converge locally uniformly to the SAME affine retained coordinate.
This proves the matching on arbitrary compact horizontal strips, not just on
the base orbit or on a supplied coordinate-convergence assumption. -/
theorem actual_full_coordinate_pullbacks_tendstoLocallyUniformlyOn
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    TendstoLocallyUniformlyOn
      (fun n ζ => c (G (n + A.cutoff) (C.discInverse n ζ)))
      (fun ζ : ℂ => c discZero + ((c discZero).im : ℂ) * ζ)
      atTop (retainedPlaneChart A hc).target := by
  have hcont : ContinuousOn (retainedDiscInverse A hc) (retainedPlaneChart A hc).target := by
    unfold retainedDiscInverse
    have hmaps : MapsTo (retainedPlaneChart A hc).symm (retainedPlaneChart A hc).target (ball (0 : ℂ) 1) := by
      simpa only [retainedPlaneChart_source] using (retainedPlaneChart A hc).mapsTo_symm
    exact (discMapExtension_mdifferentiableOn (id : unitDisc → unitDisc) mdifferentiable_id).continuousOn.comp
      (retainedPlaneChart A hc).continuousOn_symm hmaps
  have hcompose := MCWDClassification.prop52_locallyUniform_varying_composition
    A.prop52_retained_pullbacks_tendstoLocallyUniformly c.continuous
    (C.discInverse_tendstoLocallyUniformlyOn hc) hcont
  apply hcompose.congr_right
  intro ζ hζ
  exact retainedDiscInverse_coordinate hc ζ hζ
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

