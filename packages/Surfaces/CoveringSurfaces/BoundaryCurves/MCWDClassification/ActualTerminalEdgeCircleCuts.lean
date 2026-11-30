module
public import MCWDClassification.ActualFullEdgeCircleCuts
public import MCWDClassification.RetainedAxisEdgeReversal
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Exact terminal transport of the actual full-tail cut factory. Parameter
reversal preserves the SAME e and signed offset h, including for negative
banks; only d and the original parameter are reversed. -/
theorem actual_terminal_axis_bank_coherent_cuts_full_tail_avoidance
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ (u t v η : ℝ) (τ : ℝ → ℝ),a < u ∧ u < t ∧ t < v ∧ v < b ∧ 0 < η ∧ τ 0 = t ∧
        ContinuousOn τ (Icc (-η) η) ∧
        ContinuousOn (fun h => inverseAxisBank e d h (τ h)) (Icc (-η) η) ∧
        ContinuousAt τ 0 ∧ ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 ∧
        ∀ h : ℝ,|h| ≤ η →
          τ h ∈ Ioo u v ∧ inverseAxisBank e d h (τ h) ∈ sphere (inverseAxisBank e d 0 b) ρ ∧
          inverseAxisBank e d h (τ h) ∈ e.source ∧
          e (inverseAxisBank e d h (τ h)) = inverseAxisOffsetCoord d h (τ h) ∧
          (∀ w ∈ Ico a (τ h),inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 b) ρ) ∧
          (inverseAxisBank e d h '' Icc a (τ h)) ∩ sphere (inverseAxisBank e d 0 b) ρ =
            {inverseAxisBank e d h (τ h)} := by
  have hrev (h t : ℝ) : inverseAxisBank e (-d) h t = inverseAxisBank e d h (-t) := by
    simpa only [neg_neg] using inverseAxisBank_neg_neg_param e d h (-t)
  have hrevcoord (h t : ℝ) : inverseAxisOffsetCoord (-d) h t = inverseAxisOffsetCoord d h (-t) := by
    simpa only [neg_neg] using inverseAxisOffsetCoord_neg_neg_param d h (-t)
  have ht : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t htt
    rw [hrevcoord]
    exact htarget (-t) ⟨by linarith [htt.2],by linarith [htt.1]⟩
  obtain ⟨R,hR,hcuts⟩ := actual_axis_bank_coherent_cuts_full_tail_avoidance e hei (neg_ne_zero.mpr hd)
    (neg_lt_neg hab) ht
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨u,t,v,η,σ,hbu,hut,htv,hva,hη,hσ0,hσon,hcon,hσc,hcc,hdata⟩ := hcuts ρ hρ
  let τ : ℝ → ℝ := fun h => -σ h
  have hτon : ContinuousOn τ (Icc (-η) η) := by
    simpa only [τ,Function.comp_def] using continuous_neg.comp_continuousOn hσon
  have hτc : ContinuousAt τ 0 := by
    simpa only [τ,Function.comp_def] using continuous_neg.continuousAt.comp hσc
  refine ⟨-v,-t,-u,η,τ,by linarith,by linarith,by linarith,by linarith,hη,
    congrArg Neg.neg hσ0,hτon,?_,hτc,?_,?_⟩
  · simpa only [hrev] using hcon
  · simpa only [hrev] using hcc
  · intro h hh
    have hb := hdata h hh
    refine ⟨⟨by change -v < -σ h;linarith [hb.1.2],by change -σ h < -u;linarith [hb.1.1]⟩,?_,?_,?_,?_,?_⟩
    · simpa only [hrev,neg_neg] using hb.2.1
    · simpa only [hrev] using hb.2.2.1
    · simpa only [hrev,hrevcoord] using hb.2.2.2.1
    · intro w hw
      have hw' : -w ∈ Ioc (σ h) (-a) := ⟨by have hw2 : w < -σ h := hw.2;linarith,by linarith [hw.1]⟩
      simpa only [hrev,neg_neg] using hb.2.2.2.2.1 (-w) hw'
    · have himage : inverseAxisBank e (-d) h '' Icc (σ h) (-a) =
          inverseAxisBank e d h '' Icc a (-σ h) := by
        simpa only [neg_neg] using inverse_axis_reversed_interval_image e d h a (-σ h)
      have hhimage := hb.2.2.2.2.2
      rw [himage] at hhimage
      simpa only [hrev,neg_neg] using hhimage
end MCWDClassification
