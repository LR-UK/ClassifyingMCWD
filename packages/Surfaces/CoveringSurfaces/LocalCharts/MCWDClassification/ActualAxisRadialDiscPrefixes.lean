module
public import MCWDClassification.AnalyticTransverseCircleBrackets
public import MCWDClassification.ActualBankCompactTailAvoidance
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Every sufficiently small closed disk cuts an ORIGINAL full inverse-axis
edge in exactly one initial strictly radial prefix. Compact tail exclusion
and the retained positive radial window derive the exact carrier identity. -/
theorem actual_axis_initial_radial_disc_prefix
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ t : ℝ,a < t ∧ t < b ∧
      ContinuousOn (inverseAxisBank e d 0) (Icc a t) ∧
      StrictMonoOn (fun u => ‖inverseAxisBank e d 0 u-inverseAxisBank e d 0 a‖) (Icc a t) ∧
      ‖inverseAxisBank e d 0 t-inverseAxisBank e d 0 a‖ = ρ ∧
      inverseAxisBank e d 0 '' Icc a t =
        (inverseAxisBank e d 0 '' Icc a b) ∩ closedBall (inverseAxisBank e d 0 a) ρ := by
  obtain ⟨ha,_hdformula,hdv⟩ := inverse_axis_offset_bank_regular e hei hd (htarget a (left_mem_Icc.mpr hab.le))
  obtain ⟨r,R,hr,hrB,hR,hga,hm,_hpos,hhit⟩ := analytic_branch_transverse_circle_brackets
    ha hdv (show 0 < (b-a)/2 by linarith)
  have harb : a+r < b := by linarith
  obtain ⟨T,η,hT,hη,htail⟩ := actual_axis_bank_compact_tail_avoids_vertex_discs
    e hei hd (show a < a+r by linarith) harb.le htarget
  refine ⟨min R T,lt_min hR hT,?_⟩
  intro ρ hρ
  obtain ⟨u,t,v,hau,hut,htv,hvar,hts,_hla,_hlb,_hposuv,_huniq⟩ :=
    hhit ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have hat : a < t := hau.trans hut
  have htar : t < a+r := htv.trans hvar
  have htb : t < b := htar.trans harb
  have htn : ‖inverseAxisBank e d 0 t-inverseAxisBank e d 0 a‖ = ρ := by
    simpa only [mem_sphere,dist_eq_norm] using hts
  have hsub : Icc a t ⊆ Icc a (a+r) := Icc_subset_Icc_right htar.le
  refine ⟨t,hat,htb,hga.continuousOn.mono hsub,hm.mono hsub,htn,?_⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨⟨w,Icc_subset_Icc_right htb.le hw,rfl⟩,?_⟩
    rw [mem_closedBall,dist_eq_norm,← htn]
    exact hm.monotoneOn (hsub hw) ⟨hat.le,htar.le⟩ hw.2
  · rintro ⟨⟨w,hw,rfl⟩,hball⟩
    have hn : ‖inverseAxisBank e d 0 w-inverseAxisBank e d 0 a‖ ≤ ρ := by
      simpa only [mem_closedBall,dist_eq_norm] using hball
    have hwt : w ≤ t := by
      by_contra hnot
      have htw : t < w := lt_of_not_ge hnot
      by_cases hwr : w ≤ a+r
      · have hlt := hm ⟨hat.le,htar.le⟩ ⟨hw.1,hwr⟩ htw
        change ‖inverseAxisBank e d 0 t-inverseAxisBank e d 0 a‖ < ‖inverseAxisBank e d 0 w-inverseAxisBank e d 0 a‖ at hlt
        rw [htn] at hlt
        exact (not_lt_of_ge hn) hlt
      · have hfar := (htail 0 (by simpa using hη.le)).1 w ⟨(lt_of_not_ge hwr).le,hw.2⟩
        have hρT : ρ < T := hρ.2.trans_le (min_le_right _ _)
        linarith
    exact ⟨w,⟨hw.1,hwt⟩,rfl⟩

/-- The same exact initial disk prefix is parameterized from zero without
changing any physical point or replacing the original analytic edge. -/
theorem actual_axis_shifted_radial_disc_prefix
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    let γ := fun u : ℝ => inverseAxisBank e d 0 (a+u)
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ s : ℝ,0 < s ∧ s < b-a ∧
      ContinuousOn γ (Icc 0 s) ∧ InjOn γ (Icc 0 s) ∧
      StrictMonoOn (fun u => ‖γ u-γ 0‖) (Icc 0 s) ∧ ‖γ s-γ 0‖ = ρ ∧
      γ '' Icc 0 s = (inverseAxisBank e d 0 '' Icc a b) ∩ closedBall (γ 0) ρ := by
  let γ := fun u : ℝ => inverseAxisBank e d 0 (a+u)
  obtain ⟨R,hR,hprefix⟩ := actual_axis_initial_radial_disc_prefix e hei hd hab htarget
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨t,hat,htb,hc,hm,htn,himage⟩ := hprefix ρ hρ
  let s := t-a
  have hs : 0 < s := sub_pos.mpr hat
  have hmap : MapsTo (fun u : ℝ => a+u) (Icc 0 s) (Icc a t) := by
    intro u hu
    constructor <;> dsimp [s] at hu <;> linarith [hu.1,hu.2]
  have hγm : StrictMonoOn (fun u => ‖γ u-γ 0‖) (Icc 0 s) := by
    intro u hu v hv huv
    simpa only [γ,add_zero] using hm (hmap hu) (hmap hv) (show a+u < a+v by linarith)
  have hγi : InjOn γ (Icc 0 s) := by
    intro u hu v hv heq
    apply hγm.injOn hu hv
    change ‖γ u-γ 0‖ = ‖γ v-γ 0‖
    rw [heq]
  have hshift : γ '' Icc 0 s = inverseAxisBank e d 0 '' Icc a t := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨a+u,hmap hu,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨u-a,⟨sub_nonneg.mpr hu.1,by dsimp [s];linarith [hu.2]⟩,?_⟩
      simp only [γ,add_sub_cancel]
  refine ⟨s,hs,by dsimp [s];linarith,hc.comp (by fun_prop) hmap,hγi,hγm,?_,?_⟩
  · simpa only [γ,s,add_sub_cancel,add_zero] using htn
  · simpa only [γ,add_zero] using hshift.trans himage
end MCWDClassification
