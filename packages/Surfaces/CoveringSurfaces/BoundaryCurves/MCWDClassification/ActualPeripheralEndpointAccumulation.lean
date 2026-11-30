module
public import MCWDClassification.ActualPeripheralCircleAccumulation
public import MCWDClassification.ActualWholeEdgeStripDiskCorners
public import MCWDClassification.RetainedSelectedPeripheralGerms
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- Membership of an actual open physical edge in any specified carrier
propagates to its ORIGINAL inverse-axis germ; no full ambient carrier
support is required for this one-sided inclusion. -/
theorem retained_open_axis_germ_subset
    {S P : Set ℂ} (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hP : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ P) {t : ℝ} (htt : t ∈ Ioo a b) :
    ∀ᶠ z in 𝓝 (γ t : ℂ),(e z).re = 0 → z ∈ P := by
  obtain ⟨N,hN,hNeq⟩ := isOpen_induced_iff.mp hopen
  have hpN : (γ t : ℂ) ∈ N := by
    have hh : γ t ∈ γ '' Ioo a b := ⟨t,htt,rfl⟩
    rwa [← hNeq] at hh
  filter_upwards [hN.mem_nhds hpN,retained_physical_open_edge_axis_germ S γ e d a b hd hopen htarget hparam htt]
    with z hzN haxis
  intro hzaxis
  have hzS := haxis.mpr hzaxis
  have hzarc : (⟨z,hzS⟩ : S) ∈ γ '' Ioo a b := by rw [← hNeq];exact hzN
  obtain ⟨u,hu,huz⟩ := hzarc
  have hh := hP u hu
  rwa [show (γ u : ℂ) = z from congrArg Subtype.val huz] at hh
/-- The actual initial-circle transversality theorem supplies the radial
velocity. Hence the ORIGINAL peripheral branch accumulates on the SAME
inner frontier after any remaining closed obstacle missing the crossing. -/
theorem actual_selected_peripheral_initial_circle_accumulation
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
      (γ t : ℂ) ∈ sphere (γ a : ℂ) ρ →
      ∀ Q : Set ℂ,IsClosed Q → (γ t : ℂ) ∉ Q →
        (γ t : ℂ) ∈ closure ((frontier ((W \ closedBall (γ a : ℂ) ρ) \ Q) ∩ frontier Ω) \ {(γ t : ℂ)}) := by
  have ht (t : ℝ) (htt : t ∈ Icc a b) : inverseAxisOffsetCoord d 0 t ∈ e.target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget t htt
  have hp (t : ℝ) (htt : t ∈ Icc a b) : (γ t : ℂ) = inverseAxisBank e d 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam t htt
  obtain ⟨R,hR,htrans⟩ := actual_whole_axis_bank_small_circle_transversality e hei hd hab ht
  refine ⟨R,hR,?_⟩
  intro ρ hρ t htt hs
  have hpa := hp a (left_mem_Icc.mpr hab.le)
  have hpt := hp t htt
  have hs' : inverseAxisBank e d 0 t ∈ sphere (inverseAxisBank e d 0 a) ρ := by rwa [hpt,hpa] at hs
  obtain ⟨η,hη,_hcoord,hder⟩ := htrans ρ hρ
  have hdv := hder 0 (by simpa only [abs_zero] using hη.le) t htt hs'
  intro Q hQ hpQ
  have hf := retained_selected_boundary_axis_germ γ e d a b hd hopen htarget hparam hsupport hselected hdv.1
  have hpG := retained_open_axis_germ_subset γ e d a b hd hopen htarget hparam hper hdv.1
  have hq := actual_peripheral_circle_frontier_accumulation e hei hd
    (inverseAxisBank e d 0 a) hρ.1 (ht t htt) hs' hdv.2.ne' hQ
    (hpt ▸ hpQ) (hpt ▸ hf) (hpt ▸ hpG)
  simpa only [← hpa,← hpt] using hq
end MCWDClassification
