module
public import MCWDClassification.ActualPeripheralCircleCornerCharts
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Terminal ORIGINAL peripheral corners use the SAME chart, curve and
uncharged boundary. Parameter reversal preserves the coordinate-side
germ; both the occupied side and the nonzero radial velocity are derived. -/
theorem actual_selected_peripheral_terminal_circle_charts
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω)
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
      ∃ q : OpenPartialHomeomorph ℂ ℂ,(γ t : ℂ) ∈ q.source ∧ q (γ t) = 0 ∧
        (∀ z ∈ q.source,z ∈ W \ closedBall (γ b : ℂ) ρ ↔ (q z).im < 0) ∧
        (∀ z ∈ q.source,z ∈ frontier (W \ closedBall (γ b : ℂ) ρ) ↔ (q z).im = 0) ∧
        (γ t : ℂ) ∈ frontier (W \ closedBall (γ b : ℂ) ρ) := by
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
  obtain ⟨N,hN,hpN,_hNs,hside⟩ := retained_selected_peripheral_one_sided_germ hW hWΩ hΩ hΩreg
    γ e d a b hd hopen htarget hparam hsupport hselected hti (hper t hti)
  have hpNr : inverseAxisBank e (-d) 0 (-t) ∈ N := by
    simpa only [inverseAxisBank_neg_neg_param,← hpt] using hpN
  have hq := actual_one_sided_axis_exterior_circle_chart e hei (neg_ne_zero.mpr hd)
    (inverseAxisBank e (-d) 0 (-b)) hρ.1 (htRev (-t) htr) hs' hdv.2.ne' hN hpNr hside
  simpa only [inverseAxisBank_neg_neg_param,← hpb,← hpt] using hq
end MCWDClassification
