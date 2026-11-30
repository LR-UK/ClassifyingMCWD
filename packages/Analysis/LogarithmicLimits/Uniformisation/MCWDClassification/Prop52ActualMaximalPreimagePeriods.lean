module
public import MCWDClassification.Prop52ActualMaximalRoundPreimageKernel
public import MCWDClassification.Prop52CommonCoordinateNeighbourhood

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The actual based full-coordinate preimage of the single maximal
physical centred round region. -/
def maximalRoundPreimage (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) : Set ℂ :=
  connectedComponentIn ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
    prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))) 0

theorem maximalRoundPreimage_open (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    IsOpen (C.maximalRoundPreimage N n) := by
  have hp := (C.projectedCoordinate_mdifferentiableOn N n).continuousOn
  exact (hp.isOpen_inter_preimage (C.planeChart n).open_target
    (prop52_maximalRoundRegion_open _ (N.planeDomain (n+A.cutoff)).isOpen)).connectedComponentIn

/-- The actual maximal-round preimages contain a common horizontal strip
and are invariant under the author's SAME constructed positive period.
The required fundamental segment follows from the proved moving kernel. -/
theorem exists_actual_maximal_round_preimage_strip_and_periods
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop,
      IsOpen (C.maximalRoundPreimage N n) ∧
      (0 : ℂ) ∈ C.maximalRoundPreimage N n ∧ 0 < C.period n ∧
      (fun ζ : ℂ => ζ + (C.period n : ℂ)) '' C.maximalRoundPreimage N n =
        C.maximalRoundPreimage N n ∧
      {ζ : ℂ | |ζ.im| < ρ} ⊆ C.maximalRoundPreimage N n := by
  have h0s : (0 : ℂ) ∈ (retainedPlaneChart A hc).source := by
    rw [retainedPlaneChart_source]; exact mem_ball_self zero_lt_one
  have h0t : (0 : ℂ) ∈ (retainedPlaneChart A hc).target := by
    simpa only [retainedPlaneChart_zero] using (retainedPlaneChart A hc).map_source h0s
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (retainedPlaneChart A hc).open_target 0 h0t
  let ρ : ℝ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hKsub : closedBall (0 : ℂ) ρ ⊆ (retainedPlaneChart A hc).target := by
    intro ζ hζ
    exact hrsub ((mem_closedBall.mp hζ).trans_lt (half_lt_self hr))
  have hKpre := C.eventual_compact_coordinate_subset_maximal_round_preimage hc u hu D hD N
    (closedBall 0 ρ) (isCompact_closedBall 0 ρ) (convex_closedBall 0 ρ) hKsub
    (mem_closedBall_self hρ.le)
  have hsmall := C.period_limit.eventually (gt_mem_nhds (half_pos hρ))
  refine ⟨ρ/2, half_pos hρ, ?_⟩
  filter_upwards [hKpre, hsmall, C.projectedCoordinate_periods N] with n hn hs hp
  have hball : ball (0 : ℂ) ρ ⊆ C.maximalRoundPreimage N n := ball_subset_closedBall.trans hn
  have htrace : ∀ s ∈ Icc (0 : ℝ) (C.period n),
      (s : ℂ) ∈ (C.planeChart n).target ∧ C.projectedCoordinate N n (s : ℂ) ∈
        prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)) := by
    intro s hs'
    have hsnorm : ‖(s : ℂ)‖ ≤ ρ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      exact hs'.2.trans (hs.le.trans (half_le_self hρ.le))
    exact connectedComponentIn_subset
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
        prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))) 0
      (hn (mem_closedBall_zero_iff.mpr hsnorm))
  have hper : (fun ζ : ℂ => ζ + (C.period n : ℂ)) '' C.maximalRoundPreimage N n =
      C.maximalRoundPreimage N n :=
    prop52_periodic_preimage_component (C.planeChart n).target
      (prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))) (C.projectedCoordinate N n)
      (C.period n) hp.1 (C.domain_add_real n) (fun ζ hζ => (hp.2 ζ hζ).2) htrace
  exact ⟨C.maximalRoundPreimage_open N n, hball (mem_ball_self hρ), hp.1, hper,
    prop52_horizontal_strip_of_periodic_ball _ ρ (C.period n) hρ hp.1 hs hball hper⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

