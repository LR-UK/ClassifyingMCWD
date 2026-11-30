module
public import MCWDClassification.ActualTrimmedBankCircleAvoidance
public import MCWDClassification.AnalyticTransverseCircleBrackets
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Actual full-edge bank cuts with derived tail avoidance. Nonzero velocity,
the positive radial window, the circle brackets, the coherent selector and
the far-tail separation ALL come from the original analytic axis edge.
The original circle and selector are retained when the offset is shrunk. -/
theorem actual_axis_bank_coherent_cuts_full_tail_avoidance
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ (u t v η : ℝ) (τ : ℝ → ℝ),a < u ∧ u < t ∧ t < v ∧ v < b ∧ 0 < η ∧ τ 0 = t ∧
        ContinuousOn τ (Icc (-η) η) ∧
        ContinuousOn (fun h => inverseAxisBank e d h (τ h)) (Icc (-η) η) ∧
        ContinuousAt τ 0 ∧ ContinuousAt (fun h => inverseAxisBank e d h (τ h)) 0 ∧
        ∀ h : ℝ,|h| ≤ η →
          τ h ∈ Ioo u v ∧ inverseAxisBank e d h (τ h) ∈ sphere (inverseAxisBank e d 0 a) ρ ∧
          inverseAxisBank e d h (τ h) ∈ e.source ∧
          e (inverseAxisBank e d h (τ h)) = inverseAxisOffsetCoord d h (τ h) ∧
          (∀ w ∈ Ioc (τ h) b,inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 a) ρ) ∧
          (inverseAxisBank e d h '' Icc (τ h) b) ∩ sphere (inverseAxisBank e d 0 a) ρ =
            {inverseAxisBank e d h (τ h)} := by
  obtain ⟨ha,_,hdv⟩ := inverse_axis_offset_bank_regular e hei hd (htarget a (left_mem_Icc.mpr hab.le))
  obtain ⟨r,R,hr,hrB,hR,_hga,_hm,hpos,hhit⟩ := analytic_branch_transverse_circle_brackets
    ha hdv (show 0 < (b-a)/2 by linarith)
  have harb : a+r < b := by linarith
  obtain ⟨Rt,ηt,hRt,hηt,htail⟩ := actual_axis_bank_compact_tail_avoids_vertex_discs
    e hei hd (show a < a+r by linarith) harb.le htarget
  refine ⟨min R Rt,lt_min hR hRt,?_⟩
  intro ρ hρ
  have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have hρRt : ρ < Rt := hρ.2.trans_le (min_le_right _ _)
  obtain ⟨u,t,v,hau,hut,htv,hvar,hts,hla,hlb,hposuv,_huniq⟩ := hhit ρ hρR
  have htargetuv (w : ℝ) (hw : w ∈ Icc u v) : inverseAxisOffsetCoord d 0 w ∈ e.target :=
    htarget w ⟨hau.le.trans hw.1,hw.2.trans (hvar.le.trans harb.le)⟩
  obtain ⟨η₀,hη₀,τ,hτon,hcon,hτc,hcc,hbank⟩ := inverse_axis_banks_coherent_circle_trimming
    e hei hd (hut.trans htv) hρ.1 (inverseAxisBank e d 0 a) htargetuv hposuv hla hlb
  have hzero : |(0 : ℝ)| ≤ η₀ := by simpa using hη₀.le
  have hτzero : τ 0 = t := ((hbank 0 hzero).2.2.2.2 t ⟨hut,htv⟩ hts).symm
  have htargetur (w : ℝ) (hw : w ∈ Icc u (a+r)) : inverseAxisOffsetCoord d 0 w ∈ e.target :=
    htarget w ⟨hau.le.trans hw.1,hw.2.trans harb.le⟩
  have hposur (w : ℝ) (hw : w ∈ Icc u (a+r)) : 0 < deriv
      (fun z => ‖inverseAxisBank e d 0 z-inverseAxisBank e d 0 a‖^2) w :=
    hpos w ⟨hau.trans_le hw.1,hw.2⟩
  have hτur (h : ℝ) (hh : |h| ≤ η₀) : τ h ∈ Icc u (a+r) ∧
      inverseAxisBank e d h (τ h) ∈ sphere (inverseAxisBank e d 0 a) ρ :=
    ⟨⟨(hbank h hh).1.1.le,(hbank h hh).1.2.le.trans hvar.le⟩,(hbank h hh).2.1⟩
  obtain ⟨ηs,hηs,hηs₀,hside⟩ := actual_bank_circle_selector_derived_sides e hei hd hρ.1 hη₀
    (inverseAxisBank e d 0 a) htargetur hposur τ hτur
  let η := min ηs ηt
  have hη : 0 < η := lt_min hηs hηt
  have hη₀le : η ≤ η₀ := (min_le_left _ _).trans hηs₀
  have hsub : Icc (-η) η ⊆ Icc (-η₀) η₀ := Icc_subset_Icc (neg_le_neg hη₀le) hη₀le
  refine ⟨u,t,v,η,τ,hau,hut,htv,hvar.trans harb,hη,hτzero,hτon.mono hsub,hcon.mono hsub,hτc,hcc,?_⟩
  intro h hh
  have hh₀ := hh.trans hη₀le
  have hhs := hh.trans (min_le_left ηs ηt)
  have hht := hh.trans (min_le_right ηs ηt)
  have hb := hbank h hh₀
  have hout (w : ℝ) (hw : w ∈ Ioc (τ h) b) :
      inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 a) ρ := by
    by_cases hwr : w ≤ a+r
    · exact ((hside h hhs).1 w ⟨hb.1.1.le.trans hw.1.le,hwr⟩).2.2.mpr hw.1
    · have hfar := (htail h hht).1 w ⟨(lt_of_not_ge hwr).le,hw.2⟩
      rw [mem_closedBall,dist_eq_norm,not_le]
      exact hρRt.trans hfar
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hout,?_⟩
  ext z
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hws⟩
    have heq : w = τ h := by
      by_contra hne
      exact hout w ⟨lt_of_le_of_ne hw.1 (Ne.symm hne),hw.2⟩ (sphere_subset_closedBall hws)
    simp only [heq,mem_singleton_iff]
  · intro hz
    rw [mem_singleton_iff] at hz
    subst z
    exact ⟨⟨τ h,⟨le_rfl,hb.1.2.le.trans (hvar.le.trans harb.le)⟩,rfl⟩,hb.2.1⟩
end MCWDClassification
