module
public import MCWDClassification.Prop52ActualCompactDiscCoverDomain

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Every compact part of the retained full domain lies in the SAME actual
based maximal-round preimage eventually. Convexity and inclusion of0 are no
longer required: the converging actual inverse coordinates reduce to one
compact disc, whose image containment has already been proved. -/
theorem eventually_compact_subset_maximalRoundPreimage
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ (retainedPlaneChart A hc).target) :
    ∀ᶠ n in atTop, K ⊆ C.maximalRoundPreimage N n := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · simp only [hKe,empty_subset,eventually_const]
  let q := retainedPlaneChart A hc
  have hL : IsCompact ((q.symm : ℂ → ℂ) '' K) := hK.image_of_continuousOn (q.continuousOn_symm.mono hKt)
  have hLn : ((q.symm : ℂ → ℂ) '' K).Nonempty := hKne.image q.symm
  obtain ⟨a,ha,hmax⟩ := hL.exists_isMaxOn hLn continuous_norm.continuousOn
  have haU : a ∈ ball (0 : ℂ) 1 := by
    obtain ⟨w,hw,rfl⟩ := ha
    simpa only [q,retainedPlaneChart_source] using q.map_target (hKt hw)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp haU
  let r := (‖a‖+1)/2
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have har : ‖a‖ < r := by dsimp only [r]; linarith
  have hε : 0 < r-‖a‖ := sub_pos.mpr har
  have hclose := C.compact_retained_image_inverse hc K hK hKt (r-‖a‖) hε
  have hmaps := C.eventually_compact_disc_coordinates_in_maximalRoundPreimage
    hc u hu D hD N (closedBall 0 r) (isCompact_closedBall 0 r)
    (fun b hb => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hb).trans_lt hr1))
  filter_upwards [hclose,hmaps] with n hn hm
  intro w hw
  have hnorm : ‖(C.planeChart n).symm w‖ < r := by
    have hdist := hn.2 w hw
    have hmaxw : ‖q.symm w‖ ≤ ‖a‖ := hmax (mem_image_of_mem q.symm hw)
    have htri := norm_le_norm_sub_add ((C.planeChart n).symm w) (q.symm w)
    rw [← dist_eq_norm] at htri
    linarith
  have hmem := hm (mem_closedBall_zero_iff.mpr hnorm.le)
  have heq : C.coordinate n ((C.planeChart n).symm w) = w := by
    simpa only [planeChart_apply] using (C.planeChart n).right_inv (hn.1 hw)
  exact heq ▸ hmem
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
