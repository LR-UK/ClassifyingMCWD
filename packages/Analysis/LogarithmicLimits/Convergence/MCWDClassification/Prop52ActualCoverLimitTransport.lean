module
public import MCWDClassification.Prop52SignedPeriodLimitRigidity
public import MCWDClassification.Prop52ActualMaximalPreimagePeriods

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- The SAME retained full domain is connected and contains the whole real
axis; these facts follow from its conformal chart and retained height model. -/
theorem retained_target_preconnected_and_real
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    IsPreconnected (retainedPlaneChart A hc).target ∧
      ∀ r : ℝ, (r : ℂ) ∈ (retainedPlaneChart A hc).target := by
  have hsrc : IsPreconnected (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  refine ⟨?_,?_⟩
  · rw [← (retainedPlaneChart A hc).image_source_eq_target]
    exact hsrc.image _ (retainedPlaneChart A hc).continuousOn
  · intro r
    rw [A.prop52_retained_target_affine_iff hc]
    have hbase : c discZero ∈ A.domain := by
      rw [← A.coordinate_eq]
      exact A.forward_maps discZero.property
    have him : (c discZero+((c discZero).im : ℂ)*(r : ℂ)).im = (c discZero).im := by simp
    rcases A.domain_model with hd | ⟨b,hd⟩
    · rw [hd] at hbase ⊢
      simpa only [translationHalfPlane,translationStrip,mem_ofPred_eq,him] using hbase
    · rw [hd] at hbase ⊢
      simpa only [translationHalfPlane,translationStrip,mem_ofPred_eq,him] using hbase

/-- A finite holomorphic limit of the ACTUAL pulled-back disc maps gives
a limit of the SAME ambient cover maps on the retained full strip. The
varying inverses and eventual domain inclusion are already constructed. -/
theorem full_cover_limit_of_disc_pullback_limit
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (Φ : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hraw : TendstoLocallyUniformlyOn (fun n a => Φ n (C.coordinate n a)) f atTop (ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn Φ (fun ζ => f ((retainedPlaneChart A hc).symm ζ))
      atTop (retainedPlaneChart A hc).target := by
  let q := retainedPlaneChart A hc
  have hinvU : MapsTo (q.symm : ℂ → ℂ) q.target (ball (0 : ℂ) 1) := by
    intro ζ hζ
    simpa only [q,retainedPlaneChart_source] using q.map_target hζ
  have hcomp := prop52_locallyUniform_varying_composition_on_open isOpen_ball
    hraw hf.continuousOn (C.inverse_tendstoLocallyUniformlyOn hc)
    q.continuousOn_symm hinvU
  intro V hV ζ hζ
  obtain ⟨T,hT,hTU⟩ := hcomp V hV ζ hζ
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp q.open_target ζ hζ
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hKsub : closedBall ζ r ⊆ q.target :=
    fun y hy => hRU ((mem_closedBall.mp hy).trans_lt (half_lt_self hR))
  have hdom := C.eventually_compact_subset_full_domains hc (closedBall ζ r)
    (isCompact_closedBall ζ r) hKsub
  refine ⟨T ∩ closedBall ζ r,inter_mem hT (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds ζ hr)),?_⟩
  filter_upwards [hTU,hdom] with n hn hd
  intro y hy
  have heq : C.coordinate n ((C.planeChart n).symm y) = y := by
    simpa only [planeChart_apply] using (C.planeChart n).right_inv (hd hy.2)
  simpa only [heq] using hn y hy.1

/-- Primitive actual cover periods classify every finite holomorphic disc
limit in the SAME retained normalization, without a convergence hypothesis
for the full-coordinate cover maps. -/
theorem disc_pullback_limit_signed_retained_coordinate
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (Φ : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (j : ℕ → ℤ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hraw : TendstoLocallyUniformlyOn (fun n a => Φ n (C.coordinate n a)) f atTop (ball (0 : ℂ) 1))
    (hzero : ∀ᶠ n in atTop, Φ n 0 = 0)
    (hj : ∀ᶠ n in atTop, j n = 1 ∨ j n = -1)
    (hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      Φ n ((r+C.period n : ℝ) : ℂ) = Φ n (r : ℂ)+(j n : ℂ)*(C.period n : ℂ)) :
    EqOn f (retainedPlaneChart A hc) (ball (0 : ℂ) 1) ∨
      EqOn f (fun a => -(retainedPlaneChart A hc) a) (ball (0 : ℂ) 1) := by
  let q := retainedPlaneChart A hc
  have hfull := C.full_cover_limit_of_disc_pullback_limit hc Φ f hf hraw
  have hInvD : DifferentiableOn ℂ (q.symm : ℂ → ℂ) q.target := by
    simpa only [q,retainedPlaneChart,DifferentiableOn.toOpenPartialHomeomorph_target] using
      (A.prop52_normalized_retained_coordinate_geometry hc).1.differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (A.prop52_normalized_retained_coordinate_geometry hc).2
  have hInvA := hInvD.analyticOnNhd q.open_target
  have hInvU : MapsTo (q.symm : ℂ → ℂ) q.target (ball (0 : ℂ) 1) := by
    intro ζ hζ
    simpa only [q,retainedPlaneChart_source] using q.map_target hζ
  have hfullA : AnalyticOnNhd ℂ (fun ζ => f (q.symm ζ)) q.target := hf.comp hInvA hInvU
  obtain h | h := prop52_limit_signed_identity_of_shrinking_primitive_period q.target
    (retained_target_preconnected_and_real hc).1 (retained_target_preconnected_and_real hc).2
    Φ (fun ζ => f (q.symm ζ)) C.period j C.period_limit
    (C.translation.mono fun _ hn => hn.1) hzero hj hper hfull hfullA
  · left
    intro a ha
    have haS : a ∈ q.source := by simpa only [q,retainedPlaneChart_source] using ha
    have hh := h (q.map_source haS)
    simpa only [q.left_inv haS,id_eq] using hh
  · right
    intro a ha
    have haS : a ∈ q.source := by simpa only [q,retainedPlaneChart_source] using ha
    have hh := h (q.map_source haS)
    simpa only [q.left_inv haS] using hh
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
