module
public import MCWDClassification.FiniteDiscHoleFamilyOperations
public import MCWDClassification.BlaschkeModelFiniteHolePullback

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Direct form of the backward source step: a target-family extension
pulls back to a source-family extension, preserving the old components,
the old critical point, zero avoidance and the inner-disc exclusion. -/
theorem exists_model_pullback_extension
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (S T R : FiniteDiscHoleFamily)
    (hpre : S.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' T.support)
    (hc : (modelBlaschkeCritical a : ℂ) ∈ S.support)
    (hTR : T.holes ⊆ R.holes)
    (hout : Disjoint (R.support \ T.support) (ball (0 : ℂ) r))
    (hR0 : (0 : ℂ) ∉ R.support) :
    ∃ P : FiniteDiscHoleFamily, S.holes ⊆ P.holes ∧
      P.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' R.support ∧
      Disjoint (P.support \ S.support) (ball (0 : ℂ) r) ∧
      (modelBlaschkeCritical a : ℂ) ∈ P.support ∧ (0 : ℂ) ∉ P.support := by
  let N := R.difference T
  have hN : N.support = R.support \ T.support := R.support_difference T hTR
  have hd : Disjoint N.support T.support := by
    rw [hN]
    exact disjoint_left.mpr (fun _ hz hzT => hz.2 hzT)
  have hNout : Disjoint N.support (ball (0 : ℂ) r) := hN.symm ▸ hout
  obtain ⟨P, hSP, hP, hPout⟩ := exists_model_backward_hole_step ha ha1
    S T N hpre hc hd hNout
  have htarget : T.support ∪ N.support = R.support := R.support_old_union_difference T hTR
  rw [htarget] at hP
  refine ⟨P, hSP, hP, hPout, FiniteDiscHoleFamily.support_mono hSP hc, ?_⟩
  intro hz
  have h := (hP.subset hz).2
  change modelBlaschkeEval a 0 ∈ R.support at h
  rw [modelBlaschkeEval_zero] at h
  exact hR0 h

end MCWDClassification
