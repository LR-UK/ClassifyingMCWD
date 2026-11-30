module
public import MCWDClassification.Prop52ActualPlaneCoordinates

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- The explicitly normalized SAME retained complex coordinate, packaged
as the conformal chart onto the limiting strip/half-plane. -/
def retainedPlaneChart (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) : OpenPartialHomeomorph ℂ ℂ :=
  (A.prop52_normalized_retained_coordinate_geometry hc).1.differentiableOn.toOpenPartialHomeomorph
    isOpen_ball (A.prop52_normalized_retained_coordinate_geometry hc).2

@[simp] theorem retainedPlaneChart_source
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    (retainedPlaneChart A hc).source = ball (0 : ℂ) 1 := by
  simp only [retainedPlaneChart, DifferentiableOn.toOpenPartialHomeomorph_source]

@[simp] theorem retainedPlaneChart_coe
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    (retainedPlaneChart A hc : ℂ → ℂ) =
      planeExtension (fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)) := by
  simp only [retainedPlaneChart, DifferentiableOn.toOpenPartialHomeomorph_coe]

/-- Actual coordinate images exhaust every compact part of the retained
image, and their actual inverse maps converge there uniformly. The only
convergence input here is C.limit, already constructed from the deck groups. -/
theorem compact_retained_image_inverse (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, K ⊆ (C.planeChart n).target ∧
      ∀ w ∈ K, dist ((C.planeChart n).symm w) ((retainedPlaneChart A hc).symm w) < ε := by
  let q := fun v : unitDisc => (c v - c discZero) / ((c discZero).im : ℂ)
  have hconv : TendstoLocallyUniformlyOn C.coordinate (retainedPlaneChart A hc) atTop
      (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source, retainedPlaneChart_coe,
      tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    change TendstoLocallyUniformly (fun n (a : unitDisc) => C.coordinate n a)
      (fun a : unitDisc => planeExtension q (a : ℂ)) atTop
    exact C.limit.congr_right (fun a => (planeExtension_coe q a).symm)
  have he : AnalyticOnNhd ℂ (retainedPlaneChart A hc : ℂ → ℂ)
      (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source, retainedPlaneChart_coe]
    exact (A.prop52_normalized_retained_coordinate_geometry hc).1
  have hf : ∀ n, AnalyticOnNhd ℂ (C.coordinate n) (retainedPlaneChart A hc).source := by
    simpa only [retainedPlaneChart_source] using C.analytic
  have hi : ∀ n, InjOn (C.coordinate n) (retainedPlaneChart A hc).source := by
    simpa only [retainedPlaneChart_source] using C.injective
  filter_upwards [MCWDClassification.prop52_compact_target_inverse_stability
    (retainedPlaneChart A hc) he C.coordinate hf hi hconv K hK hKt ε hε] with n hn
  constructor
  · simpa only [planeChart_target, retainedPlaneChart_source] using hn.1
  · intro w hw
    simpa only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_symm_apply,
      retainedPlaneChart_source] using hn.2 w hw

/-- The inverse part of the actual full-coordinate kernel limit holds
locally uniformly on the same retained strip/half-plane. -/
theorem inverse_tendstoLocallyUniformlyOn (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    TendstoLocallyUniformlyOn (fun n => ((C.planeChart n).symm : ℂ → ℂ))
      ((retainedPlaneChart A hc).symm : ℂ → ℂ) atTop (retainedPlaneChart A hc).target := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (retainedPlaneChart A hc).open_target).mpr
  intro K hKt hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [C.compact_retained_image_inverse hc K hK hKt ε hε] with n hn
  intro w hw
  simpa only [dist_comm] using hn.2 w hw

/-- Compact subsets of the limiting full strip/half-plane are eventually
inside the actual varying full coordinate domains. -/
theorem eventually_compact_subset_full_domains (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target) :
    ∀ᶠ n in atTop, K ⊆ (C.planeChart n).target :=
  (C.compact_retained_image_inverse hc K hK hKt 1 zero_lt_one).mono fun _ hn => hn.1

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
