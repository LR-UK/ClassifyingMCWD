module
public import MCWDClassification.Prop52HolomorphicLocalLipschitz
public import MCWDClassification.Prop52RealFundamentalLifts

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL small-period disc anchors are comparable to that SAME period
in BOTH directions. These estimates are derived from the established direct
and inverse holomorphic coordinate limits, not assumed as normality inputs. -/
theorem exists_two_sided_realLift_period_bounds
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n in atTop, 0 < C.period n ∧
      a*C.period n ≤ ‖(C.realLift n (C.period n) : ℂ)‖ ∧
      ‖(C.realLift n (C.period n) : ℂ)‖ ≤ b*C.period n := by
  have hforward : TendstoLocallyUniformlyOn C.coordinate (retainedPlaneChart A hc) atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact C.limit.congr_right (fun a => (retainedPlaneChart_at_disc hc a).symm)
  have hretAna : AnalyticOnNhd ℂ (retainedPlaneChart A hc : ℂ → ℂ) (ball 0 1) := by
    rw [retainedPlaneChart_coe]
    exact (A.prop52_normalized_retained_coordinate_geometry hc).1
  obtain ⟨r,M,hr,hM,_,hfb⟩ := prop52_uniform_local_lipschitz_of_holomorphic_limit
    isOpen_ball (mem_ball_self zero_lt_one) C.coordinate (retainedPlaneChart A hc)
    (.of_forall fun n => (C.analytic n).differentiableOn) hretAna hforward
  have h0s : (0 : ℂ) ∈ (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]; exact mem_ball_self zero_lt_one
  have h0t : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source h0s
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0t
  let ρ : ℝ := R/2
  have hρ : 0 < ρ := half_pos hR
  have hKsub : closedBall (0 : ℂ) ρ ⊆ (retainedPlaneChart A hc).target :=
    fun z hz => hRU ((mem_closedBall.mp hz).trans_lt (half_lt_self hR))
  have hdom := C.eventually_compact_subset_full_domains hc (closedBall 0 ρ)
    (isCompact_closedBall 0 ρ) hKsub
  have hinvD : ∀ᶠ n in atTop, DifferentiableOn ℂ ((C.planeChart n).symm : ℂ → ℂ) (ball 0 ρ) := by
    filter_upwards [hdom] with n hn
    have hd : DifferentiableOn ℂ ((C.planeChart n).symm : ℂ → ℂ) (C.planeChart n).target := by
      simpa only [planeChart,DifferentiableOn.toOpenPartialHomeomorph_target] using
        (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
          isOpen_ball (C.injective n)
    exact hd.mono (ball_subset_closedBall.trans hn)
  have hretInvD : DifferentiableOn ℂ ((retainedPlaneChart A hc).symm : ℂ → ℂ)
      (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart,DifferentiableOn.toOpenPartialHomeomorph_target] using
      (A.prop52_normalized_retained_coordinate_geometry hc).1.differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (A.prop52_normalized_retained_coordinate_geometry hc).2
  have hretInvA : AnalyticOnNhd ℂ ((retainedPlaneChart A hc).symm : ℂ → ℂ) (ball 0 ρ) :=
    (hretInvD.analyticOnNhd (retainedPlaneChart A hc).open_target).mono (ball_subset_closedBall.trans hKsub)
  obtain ⟨s,B,hs,hB,_,hib⟩ := prop52_uniform_local_lipschitz_of_holomorphic_limit
    isOpen_ball (mem_ball_self hρ) (fun n => ((C.planeChart n).symm : ℂ → ℂ))
    ((retainedPlaneChart A hc).symm : ℂ → ℂ) hinvD hretInvA
    ((C.inverse_tendstoLocallyUniformlyOn hc).mono (ball_subset_closedBall.trans hKsub))
  have hsmall := C.period_limit.eventually (gt_mem_nhds hs)
  have hanchorSmall := C.realLift_fundamental_small hc r hr
  refine ⟨1/M,B,div_pos zero_lt_one hM,hB,?_⟩
  filter_upwards [C.translation,hfb,hib,hsmall,hanchorSmall] with n ht hnF hnI hts hsmallA
  have htnorm : ‖(C.period n : ℂ)‖ = C.period n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  have haSmall : (C.realLift n (C.period n) : ℂ) ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.mpr (hsmallA (C.period n) ⟨ht.1.le,le_rfl⟩).le
  have hlow := hnF (C.realLift n (C.period n)) haSmall
  rw [C.zero n,sub_zero,realLift_coordinate,htnorm] at hlow
  have h0 : (0 : ℂ) ∈ (C.planeChart n).source := by
    rw [C.planeChart_source]; exact mem_ball_self zero_lt_one
  have hinv0 := (C.planeChart n).left_inv h0
  rw [C.planeChart_apply,C.zero n] at hinv0
  have hhigh := hnI (C.period n : ℂ) (mem_closedBall_zero_iff.mpr (by rw [htnorm]; exact hts.le))
  rw [hinv0,sub_zero,htnorm] at hhigh
  refine ⟨ht.1,?_,?_⟩
  · rw [one_div,← div_eq_inv_mul]
    exact (div_le_iff₀ hM).mpr (by simpa only [mul_comm] using hlow)
  · simpa only [realLift_coe] using hhigh
/-- The SAME actual anchors converge to the disc origin. -/
theorem realLift_period_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    Tendsto (fun n => (C.realLift n (C.period n) : ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [C.translation,C.realLift_fundamental_small hc ε hε] with n ht hn
  simpa only [dist_zero_right] using hn (C.period n) ⟨ht.1.le,le_rfl⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
