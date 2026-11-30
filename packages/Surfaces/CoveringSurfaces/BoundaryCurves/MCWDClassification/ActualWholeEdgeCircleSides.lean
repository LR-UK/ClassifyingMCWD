module
public import MCWDClassification.ActualTrimmedBankCircleAvoidance
public import MCWDClassification.AnalyticParallelBankMetricControl
public import MCWDClassification.AnalyticTransverseCircleBrackets
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Exact whole-edge disk sides of the ORIGINAL displaced bank. The
initial compact prefix is controlled as well as the transverse bracket
and far tail; hence the selected circle has no additional intersections.
Only the signed-offset window is shrunk. -/
theorem actual_axis_bank_coherent_whole_edge_circle_sides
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
          (∀ w ∈ Icc a b,
            (inverseAxisBank e d h w ∈ ball (inverseAxisBank e d 0 a) ρ ↔ w < τ h) ∧
            (inverseAxisBank e d h w ∈ sphere (inverseAxisBank e d 0 a) ρ ↔ w = τ h) ∧
            (inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 a) ρ ↔ τ h < w)) ∧
          (inverseAxisBank e d h '' Icc a b) ∩ sphere (inverseAxisBank e d 0 a) ρ =
            {inverseAxisBank e d h (τ h)} ∧
          (inverseAxisBank e d h '' Icc a b) ∩ closedBall (inverseAxisBank e d 0 a) ρ =
            inverseAxisBank e d h '' Icc a (τ h) := by
  obtain ⟨ha,_,hdv⟩ := inverse_axis_offset_bank_regular e hei hd (htarget a (left_mem_Icc.mpr hab.le))
  obtain ⟨r,R,hr,hrB,hR,_hga,hm,hpos,hhit⟩ := analytic_branch_transverse_circle_brackets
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
  obtain ⟨ηp,hηp,_hcoordp,hcontrolp,_hdisjointp⟩ :=
    inverse_axis_parallel_banks_uniform_spherical_control e hei hd htarget (sub_pos.mpr hla)
  let η := min ηs (min ηt ηp)
  have hη : 0 < η := lt_min hηs (lt_min hηt hηp)
  have hη₀le : η ≤ η₀ := (min_le_left _ _).trans hηs₀
  have hsub : Icc (-η) η ⊆ Icc (-η₀) η₀ := Icc_subset_Icc (neg_le_neg hη₀le) hη₀le
  refine ⟨u,t,v,η,τ,hau,hut,htv,hvar.trans harb,hη,hτzero,hτon.mono hsub,hcon.mono hsub,hτc,hcc,?_⟩
  intro h hh
  have hh₀ := hh.trans hη₀le
  have hhs := hh.trans (min_le_left ηs (min ηt ηp))
  have hht := hh.trans ((min_le_right ηs (min ηt ηp)).trans (min_le_left _ _))
  have hhp := hh.trans ((min_le_right ηs (min ηt ηp)).trans (min_le_right _ _))
  have hb := hbank h hh₀
  have hout (w : ℝ) (hw : w ∈ Ioc (τ h) b) :
      inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 a) ρ := by
    by_cases hwr : w ≤ a+r
    · exact ((hside h hhs).1 w ⟨hb.1.1.le.trans hw.1.le,hwr⟩).2.2.mpr hw.1
    · have hfar := (htail h hht).1 w ⟨(lt_of_not_ge hwr).le,hw.2⟩
      rw [mem_closedBall,dist_eq_norm,not_le]
      exact hρRt.trans hfar
  have hin (w : ℝ) (hw : w ∈ Ico a (τ h)) :
      inverseAxisBank e d h w ∈ ball (inverseAxisBank e d 0 a) ρ := by
    by_cases hwu : w ≤ u
    · have hwb : w ∈ Icc a b := ⟨hw.1,hwu.trans (hut.trans (htv.trans (hvar.trans harb))).le⟩
      have hnear := ((hcontrolp h hhp).2.2 w hwb).2.2.1
      have hnorm := hm.monotoneOn
        (show w ∈ Icc a (a+r) from ⟨hw.1,hwu.trans (hut.trans (htv.trans hvar)).le⟩)
        (show u ∈ Icc a (a+r) from ⟨hau.le,(hut.trans (htv.trans hvar)).le⟩) hwu
      have htri := dist_triangle (inverseAxisBank e d h w) (inverseAxisBank e d 0 w)
        (inverseAxisBank e d 0 a)
      rw [dist_eq_norm (inverseAxisBank e d 0 w)] at htri
      apply mem_ball.mpr
      linarith
    · exact ((hside h hhs).1 w
        ⟨(lt_of_not_ge hwu).le,hw.2.le.trans (hb.1.2.le.trans hvar.le)⟩).1.mpr hw.2
  have hsides (w : ℝ) (hw : w ∈ Icc a b) :
      (inverseAxisBank e d h w ∈ ball (inverseAxisBank e d 0 a) ρ ↔ w < τ h) ∧
      (inverseAxisBank e d h w ∈ sphere (inverseAxisBank e d 0 a) ρ ↔ w = τ h) ∧
      (inverseAxisBank e d h w ∉ closedBall (inverseAxisBank e d 0 a) ρ ↔ τ h < w) := by
    rcases lt_trichotomy w (τ h) with hlt | heq | hgt
    · have hball := hin w ⟨hw.1,hlt⟩
      have hnotsp : inverseAxisBank e d h w ∉ sphere (inverseAxisBank e d 0 a) ρ := by
        intro hs
        exact (mem_ball.mp hball).ne (mem_sphere.mp hs)
      exact ⟨iff_of_true hball hlt,iff_of_false hnotsp hlt.ne,
        iff_of_false (not_not.mpr (ball_subset_closedBall hball)) (not_lt_of_ge hlt.le)⟩
    · subst w
      have hnotball : inverseAxisBank e d h (τ h) ∉ ball (inverseAxisBank e d 0 a) ρ := by
        intro hball
        exact (mem_ball.mp hball).ne (mem_sphere.mp hb.2.1)
      exact ⟨iff_of_false hnotball (lt_irrefl _),iff_of_true hb.2.1 rfl,
        iff_of_false (not_not.mpr (sphere_subset_closedBall hb.2.1)) (lt_irrefl _)⟩
    · have hnot := hout w ⟨hgt,hw.2⟩
      exact ⟨iff_of_false (fun hball => hnot (ball_subset_closedBall hball)) (not_lt_of_ge hgt.le),
        iff_of_false (fun hs => hnot (sphere_subset_closedBall hs)) hgt.ne',iff_of_true hnot hgt⟩
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hsides,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hws⟩
      simp only [(hsides w hw).2.1.mp hws,mem_singleton_iff]
    · intro hz
      rw [mem_singleton_iff] at hz
      subst z
      exact ⟨⟨τ h,⟨hau.le.trans hb.1.1.le,hb.1.2.le.trans (hvar.le.trans harb.le)⟩,rfl⟩,hb.2.1⟩
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hwb⟩
      have hle : w ≤ τ h := le_of_not_gt (fun hgt => ((hsides w hw).2.2.mpr hgt) hwb)
      exact ⟨w,⟨hw.1,hle⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hwfull : w ∈ Icc a b := ⟨hw.1,hw.2.trans (hb.1.2.le.trans (hvar.le.trans harb.le))⟩
      refine ⟨⟨w,hwfull,rfl⟩,?_⟩
      by_contra hn
      exact (not_lt_of_ge hw.2) ((hsides w hwfull).2.2.mp hn)
end MCWDClassification
