module
public import MCWDClassification.ActualPeripheralEndpointAccumulation
public import MCWDClassification.RetainedAxisEdgeReversal
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
theorem actual_selected_peripheral_terminal_circle_accumulation
    {S Ω W : Set ℂ}
    (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (d a b : ℝ) (hd : d ≠ 0) (hab : a < b) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hsupport : frontier W ⊆ S)
    (hselected : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier W)
    (hper : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier Ω) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∀ t ∈ Icc a b,
      (γ t : ℂ) ∈ sphere (γ b : ℂ) ρ →
      ∀ Q : Set ℂ,IsClosed Q → (γ t : ℂ) ∉ Q →
        (γ t : ℂ) ∈ closure ((frontier ((W \ closedBall (γ b : ℂ) ρ) \ Q) ∩ frontier Ω) \ {(γ t : ℂ)}) := by
  have ht (t : ℝ) (htt : t ∈ Icc a b) : inverseAxisOffsetCoord d 0 t ∈ e.target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget t htt
  have hp (t : ℝ) (htt : t ∈ Icc a b) : (γ t : ℂ) = inverseAxisBank e d 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam t htt
  have htRev : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t htt
    have hh := ht (-t) ⟨by linarith [htt.2],by linarith [htt.1]⟩
    simpa only [← inverseAxisOffsetCoord_neg_neg_param d 0 (-t),neg_neg] using hh
  obtain ⟨R,hR,htrans⟩ := actual_whole_axis_bank_small_circle_transversality e hei (neg_ne_zero.mpr hd) (neg_lt_neg hab) htRev
  refine ⟨R,hR,?_⟩
  intro ρ hρ t htt hs
  have hpb := hp b (right_mem_Icc.mpr hab.le)
  have hpt := hp t htt
  have htr : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg htt.2,neg_le_neg htt.1⟩
  have hs' : inverseAxisBank e (-d) 0 (-t) ∈ sphere (inverseAxisBank e (-d) 0 (-b)) ρ := by
    simpa only [inverseAxisBank_neg_neg_param,← hpt,← hpb] using hs
  obtain ⟨η,hη,_hcoord,hder⟩ := htrans ρ hρ
  have hdv := hder 0 (by simpa only [abs_zero] using hη.le) (-t) htr hs'
  have hti : t ∈ Ioo a b := ⟨by linarith [hdv.1.2],by linarith [hdv.1.1]⟩
  intro Q hQ hpQ
  have hf := retained_selected_boundary_axis_germ γ e d a b hd hopen htarget hparam hsupport hselected hti
  have hpG := retained_open_axis_germ_subset γ e d a b hd hopen htarget hparam hper hti
  have hpr : inverseAxisBank e (-d) 0 (-t) = (γ t : ℂ) := by
    simpa only [inverseAxisBank_neg_neg_param] using hpt.symm
  have hq := actual_peripheral_circle_frontier_accumulation e hei (neg_ne_zero.mpr hd)
    (inverseAxisBank e (-d) 0 (-b)) hρ.1 (htRev (-t) htr) hs' hdv.2.ne' hQ
    (hpr.symm ▸ hpQ) (hpr.symm ▸ hf) (hpr.symm ▸ hpG)
  simpa only [inverseAxisBank_neg_neg_param,← hpb,← hpt] using hq
end MCWDClassification
