module
public import MCWDClassification.ClosedRoundDiscs
public import MCWDClassification.FiniteDiscHoleFamilyOperations
public import MCWDClassification.BlaschkeModelCriticalDisc
public import MCWDClassification.BlaschkeModelOldHoleComponents

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification

/-- The first step in a source stage: adjoin the small critical-value hole
and the images of the old terminal holes, and identify its full preimage
as the old holes, their partners and the new critical preimage disc. -/
theorem exists_model_terminal_hole_step
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hi : InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r))
    (hc : r < ‖(modelBlaschkeCritical a : ℂ)‖)
    (F : FiniteDiscHoleFamily) (hFR : F.support ⊆ closedBall (0 : ℂ) r)
    (hF0 : (0 : ℂ) ∉ F.support) :
    ∃ S T : FiniteDiscHoleFamily, F.holes ⊆ S.holes ∧
      S.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' T.support ∧
      Disjoint (S.support \ F.support) (ball (0 : ℂ) r) ∧
      (modelBlaschkeCritical a : ℂ) ∈ S.support ∧
      (0 : ℂ) ∉ S.support ∧ (0 : ℂ) ∉ T.support ∧
      ∃ ε : ℝ, 0 < ε ∧ T.support =
        closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ∪
          modelBlaschkeEval a '' F.support := by
  classical
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have hclosed : F.support ⊆ closedBall (0 : ℂ) 1 :=
    hFR.trans (closedBall_subset_closedBall hr1.le)
  have hbc : ContinuousOn (modelBlaschkeEval a) F.support :=
    (modelBlaschkeEval_analyticOnNhd haa).continuousOn.mono hclosed
  have hbi : InjOn (modelBlaschkeEval a) F.support := hi.mono hFR
  have hbm : MapsTo (modelBlaschkeEval a) F.support (ball (0 : ℂ) 1) :=
    fun z hz => modelBlaschkeEval_mapsTo_disc haa (F.support_subset_disc hz)
  let B := F.image (modelBlaschkeEval a) hbc hbi hbm
  have hBs : B.support = modelBlaschkeEval a '' F.support :=
    F.support_image _ hbc hbi hbm
  have hJc : ContinuousOn (modelBlaschkePartner a) F.support :=
    (modelBlaschkePartner_analyticOnNhd haa).continuousOn.mono
      (F.support_subset_disc.trans ball_subset_closedBall)
  have hJi : InjOn (modelBlaschkePartner a) F.support := by
    intro x hx y hy h
    have he := congrArg (modelBlaschkePartner a) h
    rwa [modelBlaschkePartner_involutive haa (mem_ball_zero_iff.mp (F.support_subset_disc hx)),
      modelBlaschkePartner_involutive haa (mem_ball_zero_iff.mp (F.support_subset_disc hy))] at he
  have hJm : MapsTo (modelBlaschkePartner a) F.support (ball (0 : ℂ) 1) :=
    fun z hz => modelBlaschkePartner_mapsTo_disc haa (F.support_subset_disc hz)
  let J := F.image (modelBlaschkePartner a) hJc hJi hJm
  have hJs : J.support = modelBlaschkePartner a '' F.support := F.support_image _ hJc hJi hJm
  have hcnot : (modelBlaschkeCritical a : ℂ) ∉ closedBall (0 : ℂ) r :=
    fun h => (not_le_of_gt hc) (mem_closedBall_zero_iff.mp h)
  have hJout := modelBlaschke_partner_image_disjoint_inner ha ha1 hr1 hi hcnot hFR
  have hFJ : Disjoint F.support J.support := by
    rw [hJs]
    exact (hJout.mono_right hFR).symm
  let S0 := F.union J hFJ
  have hS0s : S0.support = F.support ∪ J.support := F.support_union J hFJ
  have hS0pre : S0.support = ball (0 : ℂ) 1 ∩
      (modelBlaschkeEval a) ⁻¹' B.support := by
    rw [hS0s, hJs, hBs, modelBlaschke_preimage_image_eq haa F.support_subset_disc]
  obtain ⟨ε, ρ, hε, _, hρ, hKD, hsep, hhomeo⟩ :=
    exists_model_critical_deleted_disc ha ha1 hr1 hc (by norm_num : (0 : ℝ) < 1)
  let K := closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε
  let C := ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' K
  have hKt : IsClosedTopologicalDisc K := isClosedTopologicalDisc_closedBall _ hε
  have hCt : IsClosedTopologicalDisc C := ⟨ρ, hρ, hhomeo⟩
  let KF := FiniteDiscHoleFamily.singleton K hKt hKD
  let CF := FiniteDiscHoleFamily.singleton C hCt inter_subset_left
  have hKFs : KF.support = K := FiniteDiscHoleFamily.support_singleton _ _ _
  have hCFs : CF.support = C := FiniteDiscHoleFamily.support_singleton _ _ _
  have hKB : Disjoint K B.support := by
    rw [hBs]
    exact hsep.mono_right (image_mono hFR)
  have hKFB : Disjoint KF.support B.support := hKFs.symm ▸ hKB
  let T := KF.union B hKFB
  have hTs : T.support = K ∪ B.support := by
    rw [FiniteDiscHoleFamily.support_union, hKFs]
  have hS0CF : Disjoint S0.support CF.support := by
    rw [hCFs, hS0pre]
    apply disjoint_left.mpr
    rintro z ⟨_, hzB⟩ ⟨_, hzK⟩
    exact disjoint_left.mp hKB hzK hzB
  let S := S0.union CF hS0CF
  have hSs : S.support = S0.support ∪ C := by
    rw [FiniteDiscHoleFamily.support_union, hCFs]
  have hST : S.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' T.support := by
    rw [hSs, hTs, preimage_union, inter_union_distrib_left, ← hS0pre]
    exact union_comm _ _
  have h0im : (0 : ℂ) ∈ modelBlaschkeEval a '' closedBall (0 : ℂ) r :=
    ⟨0, mem_closedBall_self hr0.le, modelBlaschkeEval_zero a⟩
  have hK0 : (0 : ℂ) ∉ K := fun hz => disjoint_left.mp hsep hz h0im
  have hB0 : (0 : ℂ) ∉ B.support := by
    rw [hBs]
    rintro ⟨x, hx, hx0⟩
    have he : x = 0 := hi (hFR hx) (mem_closedBall_self hr0.le)
      (hx0.trans (modelBlaschkeEval_zero a).symm)
    exact hF0 (he ▸ hx)
  have hT0 : (0 : ℂ) ∉ T.support := by
    rw [hTs]
    rintro (h | h)
    · exact hK0 h
    · exact hB0 h
  have hS0 : (0 : ℂ) ∉ S.support := by
    intro hz
    have h := (hST.subset hz).2
    change modelBlaschkeEval a 0 ∈ T.support at h
    rw [modelBlaschkeEval_zero] at h
    exact hT0 h
  have hcC : (modelBlaschkeCritical a : ℂ) ∈ C :=
    ⟨mem_ball_zero_iff.mpr (modelBlaschkeCritical_norm_lt_one ha ha1),
      mem_closedBall_self hε.le⟩
  have hCout : Disjoint C (ball (0 : ℂ) r) := by
    apply disjoint_left.mpr
    rintro z ⟨_, hzK⟩ hzr
    exact disjoint_left.mp hsep hzK ⟨z, ball_subset_closedBall hzr, rfl⟩
  refine ⟨S, T, ?_, hST, ?_, hSs.symm ▸ Or.inr hcC, hS0, hT0, ε, hε, ?_⟩
  · change F.holes ⊆ (F.holes ∪ J.holes) ∪ CF.holes
    exact Finset.subset_union_left.trans Finset.subset_union_left
  · apply disjoint_left.mpr
    rintro z ⟨hzS, hzF⟩ hzr
    rw [hSs, hS0s, hJs] at hzS
    rcases hzS with (hz | hz) | hz
    · exact hzF hz
    · exact disjoint_left.mp hJout hz (ball_subset_closedBall hzr)
    · exact disjoint_left.mp hCout hz hzr
  · rw [hTs, hBs]

end MCWDClassification
