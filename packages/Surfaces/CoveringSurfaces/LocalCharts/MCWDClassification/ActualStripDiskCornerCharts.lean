module
public import MCWDClassification.ActualBankCirclePairCoordinates
public import MCWDClassification.ActualStripBankLocalExterior
public import MCWDClassification.ActualQuadrantCornerCoordinates
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- At a transverse ORIGINAL signed bank/circle intersection, the actual
complement of the strip and vertex disk has a constructed half-plane chart
and its OWN frontier has a constructed real-axis chart. Both strip sides
are derived, not assumed; the physical region is unchanged. -/
theorem actual_strip_disk_exterior_corner_chart
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b h t ρ : ℝ} (hd : d ≠ 0) (hh : 0 < h) (hρ : 0 < ρ)
    (ht : t ∈ Ioo a b) (c : ℂ) (sign : Bool)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ s ∈ Icc a b,inverseAxisOffsetCoord d k s ∈ e.target)
    (hs : inverseAxisBank e d (if sign then h else -h) t ∈ sphere c ρ)
    (hder : deriv (fun u => ‖inverseAxisBank e d (if sign then h else -h) u-c‖^2) t ≠ 0) :
    let x := inverseAxisBank e d (if sign then h else -h) t
    let U := (axisClosedStrip e d a b h ∪ closedBall c ρ)ᶜ
    ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
      (∀ z ∈ q.source,z ∈ U ↔ (q z).im < 0) ∧
      (∀ z ∈ q.source,z ∈ frontier U ↔ (q z).im = 0) := by
  let k := if sign then h else -h
  let x := inverseAxisBank e d k t
  let U := (axisClosedStrip e d a b h ∪ closedBall c ρ)ᶜ
  have hk : |k| ≤ h := by
    cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh] <;> exact le_rfl
  obtain ⟨v,hxv,_hvs,hv0,hv⟩ := exists_actual_bank_circle_pair_coordinate e hei hd c
    (htarget k hk t (Ioo_subset_Icc_self ht)) hs hder
  obtain ⟨N,hN,hxN,_hNs,hside⟩ := actual_axis_strip_local_exterior_side e hd hh ht htarget sign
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
  have hqU : ∀ z ∈ q.source,z ∈ U ↔ (q z).im < 0 := by
    intro z hz
    have hzN : z ∈ (v.restr N).source := hz.1.1
    rw [v.restr_source' N hN] at hzN
    change z ∈ U ↔ (negativeQuadrantCornerHomeomorph (T (v z))).im < 0
    rw [negativeQuadrantCornerHomeomorph_im_lt_zero,(hT (v z)).1,(hT (v z)).2,
      (hv z hzN.1).1,(hv z hzN.1).2]
    change (¬ (z ∈ axisClosedStrip e d a b h ∨ z ∈ closedBall c ρ)) ↔ _
    rw [not_or,← hout]
    exact and_congr (hside z hzN.2) Iff.rfl
  exact ⟨q,hxq,hq0,hqU,frontier_axis_of_local_lower_halfplane q U hqU⟩
end MCWDClassification
