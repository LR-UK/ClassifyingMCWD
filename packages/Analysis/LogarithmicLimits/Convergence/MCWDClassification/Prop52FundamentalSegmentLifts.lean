module
public import MCWDClassification.Prop52ActualFullCoordinateKernel

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

@[simp] theorem retainedPlaneChart_at_disc
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (a : unitDisc) :
    retainedPlaneChart A hc a = (c a - c discZero) / ((c discZero).im : ℂ) := by
  rw [retainedPlaneChart_coe]
  exact planeExtension_coe _ a

@[simp] theorem retainedPlaneChart_zero
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) : retainedPlaneChart A hc 0 = 0 := by
  have h := retainedPlaneChart_at_disc (A := A) hc discZero
  have hz : (discZero : ℂ) = 0 := rfl
  rw [hz] at h
  simpa only [sub_self, zero_div] using h

@[simp] theorem retainedPlaneChart_inverse_zero
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) : (retainedPlaneChart A hc).symm 0 = 0 := by
  have h0 : (0 : ℂ) ∈ (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]
    exact mem_ball_self zero_lt_one
  have h := (retainedPlaneChart A hc).left_inv h0
  rwa [retainedPlaneChart_zero] at h

/-- The lifts of the actual real fundamental segments shrink to the disc
origin uniformly. This follows from the PROVED inverse kernel limit and
period convergence; compact inverse control is not an assumption. -/
theorem fundamental_segment_inverse_small (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (C.period n),
      (s : ℂ) ∈ (C.planeChart n).target ∧ ‖(C.planeChart n).symm (s : ℂ)‖ < ε := by
  have h0s : (0 : ℂ) ∈ (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]
    exact mem_ball_self zero_lt_one
  have h0t : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source h0s
  have hcont := (retainedPlaneChart A hc).continuousAt_symm h0t
  obtain ⟨η, hη, hηcontrol⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0t
  let ρ := min (r / 2) (η / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hη)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρη : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hK : closedBall (0 : ℂ) ρ ⊆ (retainedPlaneChart A hc).target := by
    intro w hw
    exact hrball ((mem_closedBall.mp hw).trans_lt hρr)
  filter_upwards [C.compact_retained_image_inverse hc (closedBall 0 ρ)
      (isCompact_closedBall 0 ρ) hK (ε / 2) (half_pos hε),
    C.period_limit.eventually (gt_mem_nhds hρ)] with n hn htn
  intro s hs
  have hsnorm : ‖(s : ℂ)‖ < ρ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htn
  have hsK : (s : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.mpr hsnorm.le
  refine ⟨hn.1 hsK, ?_⟩
  have h1 := hn.2 (s : ℂ) hsK
  have h2 := hηcontrol (show dist (s : ℂ) 0 < η from by
    simpa only [dist_zero_right] using hsnorm.trans hρη)
  rw [retainedPlaneChart_inverse_zero, dist_zero_right] at h2
  calc
    ‖(C.planeChart n).symm (s : ℂ)‖ ≤
        dist ((C.planeChart n).symm (s : ℂ)) ((retainedPlaneChart A hc).symm (s : ℂ)) +
          ‖(retainedPlaneChart A hc).symm (s : ℂ)‖ := by
            simpa only [dist_zero_right] using dist_triangle
              ((C.planeChart n).symm (s : ℂ)) ((retainedPlaneChart A hc).symm (s : ℂ)) 0
    _ < ε := by linarith

/-- The actual fundamental segment therefore has disc lifts uniformly near
0 satisfying the exact coordinate equation, for later deck-identification
and projected-loop arguments. -/
theorem fundamental_segment_lift_control (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (C.period n), ∃ a : unitDisc,
      C.coordinate n a = (s : ℂ) ∧ ‖(a : ℂ)‖ < ε := by
  filter_upwards [C.fundamental_segment_inverse_small hc ε hε] with n hn
  intro s hs
  have hb : (C.planeChart n).symm (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [planeChart_source] using (C.planeChart n).map_target (hn s hs).1
  refine ⟨⟨(C.planeChart n).symm (s : ℂ), hb⟩, ?_, (hn s hs).2⟩
  simpa only [planeChart_apply] using (C.planeChart n).right_inv (hn s hs).1

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

