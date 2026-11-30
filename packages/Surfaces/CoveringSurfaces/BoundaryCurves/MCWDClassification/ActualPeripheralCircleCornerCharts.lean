module
public import MCWDClassification.RetainedSelectedPeripheralGerms
public import MCWDClassification.ActualWholeEdgeStripDiskCorners
public import MCWDClassification.ActualClosedStripReversal
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The ORIGINAL one-sided boundary and an exterior vertex-circle cut
form a derived half-plane corner in their genuine transverse coordinates.
No boundary is displaced and no peripheral length is introduced. -/
theorem actual_one_sided_axis_exterior_circle_chart
    {W N : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target) {d t ρ : ℝ} (hd : d ≠ 0)
    (c : ℂ) (hρ : 0 < ρ) (ht : inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hs : inverseAxisBank e d 0 t ∈ sphere c ρ)
    (hder : deriv (fun u => ‖inverseAxisBank e d 0 u-c‖^2) t ≠ 0)
    (hN : IsOpen N) (hxN : inverseAxisBank e d 0 t ∈ N)
    (hside : (∀ z ∈ N,z ∈ W ↔ (e z).re < 0) ∨
      (∀ z ∈ N,z ∈ W ↔ 0 < (e z).re)) :
    let x := inverseAxisBank e d 0 t
    ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
      (∀ z ∈ q.source,z ∈ W \ closedBall c ρ ↔ (q z).im < 0) ∧
      (∀ z ∈ q.source,z ∈ frontier (W \ closedBall c ρ) ↔ (q z).im = 0) ∧
      x ∈ frontier (W \ closedBall c ρ) := by
  let x := inverseAxisBank e d 0 t
  obtain ⟨sign,hside'⟩ : ∃ sign : Bool,∀ z ∈ N,z ∈ W ↔ (if sign then 0 < (e z).re else (e z).re < 0) := by
    rcases hside with hl | hr
    · exact ⟨false,hl⟩
    · exact ⟨true,hr⟩
  obtain ⟨v,hxv,_hvs,hv0,hv⟩ := exists_actual_bank_circle_pair_coordinate e hei hd c ht hs hder
  let vN := v.restr N
  have hxvN : x ∈ vN.source := by
    rw [v.restr_source' N hN]
    exact ⟨hxv,hxN⟩
  let T : ℂ ≃ₜ ℂ := if sign then Homeomorph.neg ℂ else halfBranchReReflection.trans (Homeomorph.neg ℂ)
  have hT0 : T 0 = 0 := by
    cases sign
    · change -halfBranchReReflection 0 = 0
      have hr : halfBranchReReflection 0 = 0 := by
        apply Complex.ext
        · change -(0 : ℝ) = 0
          exact neg_zero
        · change (0 : ℝ) = 0
          rfl
      rw [hr,neg_zero]
    · change -(0 : ℂ) = 0
      exact neg_zero
  have hT (z : ℂ) : ((T z).re < 0 ↔ (if sign then 0 < z.re else z.re < 0)) ∧
      ((T z).im < 0 ↔ 0 < z.im) := by
    cases sign
    · change (-(-z.re) < 0 ↔ z.re < 0) ∧ (-z.im < 0 ↔ 0 < z.im)
      simp only [neg_neg,neg_lt_zero,and_self]
    · change (-z.re < 0 ↔ 0 < z.re) ∧ (-z.im < 0 ↔ 0 < z.im)
      simp only [neg_lt_zero,and_self]
  let q := (vN.trans T.toOpenPartialHomeomorph).trans negativeQuadrantCornerHomeomorph.toOpenPartialHomeomorph
  have hxq : x ∈ q.source := ⟨⟨hxvN,mem_univ _⟩,mem_univ _⟩
  have hq0 : q x = 0 := by
    change negativeQuadrantCornerHomeomorph (T (v x)) = 0
    rw [hv0,hT0,negativeQuadrantCornerHomeomorph_zero]
  have hout (z : ℂ) : z ∉ closedBall c ρ ↔ 0 < ‖z-c‖^2-ρ^2 := by
    simp only [mem_closedBall,dist_eq_norm,not_le]
    constructor <;> intro hz <;> nlinarith [norm_nonneg (z-c)]
  have hqU : ∀ z ∈ q.source,z ∈ W \ closedBall c ρ ↔ (q z).im < 0 := by
    intro z hz
    have hzN : z ∈ (v.restr N).source := hz.1.1
    rw [v.restr_source' N hN] at hzN
    change (z ∈ W ∧ z ∉ closedBall c ρ) ↔ (negativeQuadrantCornerHomeomorph (T (v z))).im < 0
    rw [negativeQuadrantCornerHomeomorph_im_lt_zero,(hT (v z)).1,(hT (v z)).2,
      (hv z hzN.1).1,(hv z hzN.1).2,sub_zero,← hout]
    exact and_congr (hside' z hzN.2) Iff.rfl
  have hqfront := frontier_axis_of_local_lower_halfplane q (W \ closedBall c ρ) hqU
  exact ⟨q,hxq,hq0,hqU,hqfront,(hqfront x hxq).mpr (by rw [hq0];rfl)⟩

/-- Every small initial vertex-circle crossing of an ACTUAL selected
peripheral edge has a constructed corner on the OWN frontier of the
unchanged layer minus the disk. The occupied side and radial derivative
are both derived from original edge data and target regular openness. -/
theorem actual_selected_peripheral_initial_circle_charts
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
      (γ t : ℂ) ∈ sphere (γ a : ℂ) ρ →
      ∃ q : OpenPartialHomeomorph ℂ ℂ,(γ t : ℂ) ∈ q.source ∧ q (γ t) = 0 ∧
        (∀ z ∈ q.source,z ∈ W \ closedBall (γ a : ℂ) ρ ↔ (q z).im < 0) ∧
        (∀ z ∈ q.source,z ∈ frontier (W \ closedBall (γ a : ℂ) ρ) ↔ (q z).im = 0) ∧
        (γ t : ℂ) ∈ frontier (W \ closedBall (γ a : ℂ) ρ) := by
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
  obtain ⟨N,hN,hpN,_hNs,hside⟩ := retained_selected_peripheral_one_sided_germ hW hWΩ hΩ hΩreg
    γ e d a b hd hopen htarget hparam hsupport hselected hdv.1 (hper t hdv.1)
  have hq := actual_one_sided_axis_exterior_circle_chart e hei hd (inverseAxisBank e d 0 a) hρ.1
    (ht t htt) hs' hdv.2.ne' hN (hpt ▸ hpN) hside
  simpa only [← hpa,← hpt] using hq
end MCWDClassification
