module
public import MCWDClassification.ActualInnerStripDiskCorners
public import MCWDClassification.ActualClosedStripReversal
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Terminal corner charts retain the ORIGINAL strip, chart and signed
bank offset; reversal changes only the parameter and d. -/
theorem actual_terminal_axis_strip_small_circle_corner_charts
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,∀ sign : Bool,∀ t ∈ Icc a b,
        inverseAxisBank e d (if sign then h else -h) t ∈ sphere (inverseAxisBank e d 0 b) ρ →
        let x := inverseAxisBank e d (if sign then h else -h) t
        let U := (axisClosedStrip e d a b h ∪ closedBall (inverseAxisBank e d 0 b) ρ)ᶜ
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ U ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier U ↔ (q z).im = 0) := by
  have htRev : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t ht
    have hh := htarget (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa only [← inverseAxisOffsetCoord_neg_neg_param d 0 (-t),neg_neg] using hh
  obtain ⟨R,hR,hcorners⟩ := actual_whole_axis_strip_small_circle_corner_charts e hei
    (neg_ne_zero.mpr hd) (neg_lt_neg hab) htRev
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,hη,hq⟩ := hcorners ρ hρ
  refine ⟨η,hη,?_⟩
  intro h hh sign t ht hs
  have htr : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩
  have hsr : inverseAxisBank e (-d) (if sign then h else -h) (-t) ∈
      sphere (inverseAxisBank e (-d) 0 (-b)) ρ := by
    simpa only [inverseAxisBank_neg_neg_param] using hs
  simpa only [inverseAxisBank_neg_neg_param,axis_closed_strip_reverse] using hq h hh sign (-t) htr hsr

/-- ONE radius and ONE width window give actual inner-region corner charts
at BOTH endpoints of EVERY retained edge. The closed residual obstacles
are excluded locally by their actual point nonmembership. All selectors,
edge labels, signed offsets and original strips remain unchanged. -/
theorem finite_actual_two_ended_inner_strip_corner_charts
    {ι : Type*} [Fintype ι]
    (e : ι → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ i : ι,∀ h ∈ Ioc 0 η,∀ sign : Bool,∀ t ∈ Icc (a i) (b i),∀ p : ℂ,
        (p = inverseAxisBank (e i) (d i) 0 (a i) ∨ p = inverseAxisBank (e i) (d i) 0 (b i)) →
        inverseAxisBank (e i) (d i) (if sign then h else -h) t ∈ sphere p ρ →
        let x := inverseAxisBank (e i) (d i) (if sign then h else -h) t
        ∀ W K : Set ℂ,IsOpen W → x ∈ W → IsClosed K → x ∉ K →
        let A := W \ (axisClosedStrip (e i) (d i) (a i) (b i) h ∪ closedBall p ρ ∪ K)
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ A ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier A ↔ (q z).im = 0) ∧ x ∈ frontier A := by
  classical
  have hfirst (i : ι) := actual_whole_axis_strip_small_circle_corner_charts (e i) (hei i) (hd i) (hab i) (htarget i)
  have hlast (i : ι) := actual_terminal_axis_strip_small_circle_corner_charts (e i) (hei i) (hd i) (hab i) (htarget i)
  choose R₀ hR₀ hf using hfirst
  choose R₁ hR₁ hl using hlast
  obtain ⟨R,hR,hRle⟩ := finite_positive_family_common_lower_bound (fun i => min (R₀ i) (R₁ i))
    (fun i => lt_min (hR₀ i) (hR₁ i))
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  have hρ₀ (i : ι) : ρ ∈ Ioo 0 (R₀ i) := ⟨hρ.1,hρ.2.trans_le ((hRle i).trans (min_le_left _ _))⟩
  have hρ₁ (i : ι) : ρ ∈ Ioo 0 (R₁ i) := ⟨hρ.1,hρ.2.trans_le ((hRle i).trans (min_le_right _ _))⟩
  choose η₀ hη₀ hq₀ using fun i => hf i ρ (hρ₀ i)
  choose η₁ hη₁ hq₁ using fun i => hl i ρ (hρ₁ i)
  obtain ⟨η,hη,hηle⟩ := finite_positive_family_common_lower_bound (fun i => min (η₀ i) (η₁ i))
    (fun i => lt_min (hη₀ i) (hη₁ i))
  refine ⟨η,hη,?_⟩
  intro i h hh sign t ht p hp hs
  dsimp only
  intro W K hW hxW hK hxK
  have hcorner : ∃ q : OpenPartialHomeomorph ℂ ℂ,
      inverseAxisBank (e i) (d i) (if sign then h else -h) t ∈ q.source ∧
      q (inverseAxisBank (e i) (d i) (if sign then h else -h) t) = 0 ∧
      (∀ z ∈ q.source,z ∈ (axisClosedStrip (e i) (d i) (a i) (b i) h ∪ closedBall p ρ)ᶜ ↔ (q z).im < 0) ∧
      (∀ z ∈ q.source,z ∈ frontier (axisClosedStrip (e i) (d i) (a i) (b i) h ∪ closedBall p ρ)ᶜ ↔ (q z).im = 0) := by
    rcases hp with rfl | rfl
    · exact hq₀ i h ⟨hh.1,hh.2.trans ((hηle i).trans (min_le_left _ _))⟩ sign t ht hs
    · exact hq₁ i h ⟨hh.1,hh.2.trans ((hηle i).trans (min_le_right _ _))⟩ sign t ht hs
  obtain ⟨q,hxq,hq0,hqU,_⟩ := hcorner
  have hset : (W ∩ (axisClosedStrip (e i) (d i) (a i) (b i) h ∪ closedBall p ρ)ᶜ) \ K =
      W \ (axisClosedStrip (e i) (d i) (a i) (b i) h ∪ closedBall p ρ ∪ K) := by
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff,mem_union,not_or]
    tauto
  simpa only [hset] using
    local_halfplane_chart_after_closed_obstacle_exclusion hW hxW hK hxK q hxq hq0 hqU
end MCWDClassification
