module
public import MCWDClassification.ActualWholeEdgeCircleSides
public import MCWDClassification.ActualAnalyticBankCircleCuts
public import MCWDClassification.ActualStripDiskCornerCharts
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- EVERY crossing of the ORIGINAL full edge with a sufficiently small
vertex circle has positive radial derivative for all small signed offsets.
The proof identifies the existing global unique crossing with the derived
positive-velocity local bracket; strict monotonicity alone is not used to
infer a nonzero derivative. No crossing selector is changed. -/
theorem actual_whole_axis_bank_small_circle_transversality
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      (∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target) ∧
      ∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc a b,
        inverseAxisBank e d k t ∈ sphere (inverseAxisBank e d 0 a) ρ →
        t ∈ Ioo a b ∧ 0 < deriv
          (fun u => ‖inverseAxisBank e d k u-inverseAxisBank e d 0 a‖^2) t := by
  obtain ⟨Rg,hRg,hglobal⟩ := actual_axis_bank_coherent_whole_edge_circle_sides e hei hd hab htarget
  obtain ⟨Rl,hRl,hlocal⟩ := actual_inverse_axis_banks_small_circle_cuts e hei hd
    (show 0 < (b-a)/2 by linarith) (htarget a (left_mem_Icc.mpr hab.le))
  refine ⟨min Rg Rl,lt_min hRg hRl,?_⟩
  intro ρ hρ
  obtain ⟨ug,tg,vg,ηg,τg,haug,hutg,htvg,hvgb,hηg,_hτg,_hτgc,_hgc,_hτga,_hga,hg⟩ :=
    hglobal ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨u,t,v,ηl,τl,hau,hut,htv,hvb,hηl,_hτl,_hlc,_hlpc,hpos,hl⟩ :=
    hlocal ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  have hvb' : v < b := by linarith
  have htargetuv (s : ℝ) (hs : s ∈ Icc u v) : inverseAxisOffsetCoord d 0 s ∈ e.target :=
    htarget s ⟨hau.le.trans hs.1,hs.2.trans hvb'.le⟩
  obtain ⟨ηr,hηr,hr⟩ := inverse_axis_banks_uniform_radial_transversality e hei hd
    (inverseAxisBank e d 0 a) htargetuv hpos
  obtain ⟨ηc,hηc,hcoord,_hcontrol,_hdis⟩ :=
    inverse_axis_parallel_banks_uniform_spherical_control e hei hd htarget zero_lt_one
  let η := min ηg (min ηl (min ηr ηc))
  have hη : 0 < η := lt_min hηg (lt_min hηl (lt_min hηr hηc))
  have hηg' : η ≤ ηg := min_le_left _ _
  have hηl' : η ≤ ηl := (min_le_right _ _).trans (min_le_left _ _)
  have hηr' : η ≤ ηr := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc' : η ≤ ηc := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η,hη,fun k hk => hcoord k (hk.trans hηc'),?_⟩
  intro k hk s hs hss
  have hglob := hg k (hk.trans hηg')
  have hloc := hl k (hk.trans hηl')
  have hlocfull : τl k ∈ Icc a b := ⟨hau.le.trans hloc.1.1.le,hloc.1.2.le.trans hvb'.le⟩
  have heq : s = τl k := ((hglob.2.2.2.2.1 s hs).2.1.mp hss).trans
    (((hglob.2.2.2.2.1 (τl k) hlocfull).2.1.mp hloc.2.1).symm)
  rw [heq]
  exact ⟨⟨hau.trans hloc.1.1,hloc.1.2.trans hvb'⟩,
    ((hr k (hk.trans hηr')).1 (τl k) (Ioo_subset_Icc_self hloc.1)).2⟩

/-- The actual full edge therefore supplies corner charts at EVERY one of
its displaced signed bank/vertex-circle crossings after reducing only the
common width. No transversality, corner chart or selector is assumed. -/
theorem actual_whole_axis_strip_small_circle_corner_charts
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,∀ sign : Bool,∀ t ∈ Icc a b,
        inverseAxisBank e d (if sign then h else -h) t ∈ sphere (inverseAxisBank e d 0 a) ρ →
        let x := inverseAxisBank e d (if sign then h else -h) t
        let U := (axisClosedStrip e d a b h ∪ closedBall (inverseAxisBank e d 0 a) ρ)ᶜ
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ U ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier U ↔ (q z).im = 0) := by
  obtain ⟨R,hR,hdata⟩ := actual_whole_axis_bank_small_circle_transversality e hei hd hab htarget
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,hη,hcoord,htrans⟩ := hdata ρ hρ
  refine ⟨η,hη,?_⟩
  intro h hh sign t ht hs
  have hk : |(if sign then h else -h : ℝ)| ≤ η := by
    cases sign <;> simpa only [Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh.1] using hh.2
  have hdv := htrans _ hk t ht hs
  exact actual_strip_disk_exterior_corner_chart e hei hd hh.1 hρ.1 hdv.1
    (inverseAxisBank e d 0 a) sign (fun k hk' => hcoord k (hk'.trans hh.2)) hs hdv.2.ne'
end MCWDClassification
