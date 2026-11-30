module
public import MCWDClassification.ActualWholeEdgeStripDiskCorners
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Restrict an actual local half-plane chart to an occupied open set and
exclude the remaining closed obstacles. The frontier is the frontier of
that SAME inner set, not the model frontier assumed as a certificate. -/
theorem local_halfplane_chart_after_closed_obstacle_exclusion
    {U W K : Set ℂ} {x : ℂ} (hW : IsOpen W) (hxW : x ∈ W)
    (hK : IsClosed K) (hxK : x ∉ K)
    (q : OpenPartialHomeomorph ℂ ℂ) (hxq : x ∈ q.source) (hq0 : q x = 0)
    (hU : ∀ z ∈ q.source,z ∈ U ↔ (q z).im < 0) :
    ∃ v : OpenPartialHomeomorph ℂ ℂ,x ∈ v.source ∧ v x = 0 ∧
      (∀ z ∈ v.source,z ∈ (W ∩ U) \ K ↔ (v z).im < 0) ∧
      (∀ z ∈ v.source,z ∈ frontier ((W ∩ U) \ K) ↔ (v z).im = 0) ∧
      x ∈ frontier ((W ∩ U) \ K) := by
  let N := W ∩ Kᶜ
  have hN : IsOpen N := hW.inter hK.isOpen_compl
  let v := q.restr N
  have hvx : x ∈ v.source := by
    rw [q.restr_source' N hN]
    exact ⟨hxq,hxW,hxK⟩
  have hv0 : v x = 0 := hq0
  have hvU : ∀ z ∈ v.source,z ∈ (W ∩ U) \ K ↔ (v z).im < 0 := by
    intro z hz
    change z ∈ (q.restr N).source at hz
    rw [q.restr_source' N hN] at hz
    change (z ∈ W ∧ z ∈ U) ∧ z ∉ K ↔ (q z).im < 0
    exact ⟨fun h => (hU z hz.1).mp h.1.2,fun h => ⟨⟨hz.2.1,(hU z hz.1).mpr h⟩,hz.2.2⟩⟩
  have hvfront := frontier_axis_of_local_lower_halfplane v ((W ∩ U) \ K) hvU
  refine ⟨v,hvx,hv0,hvU,hvfront,?_⟩
  exact (hvfront x hvx).mpr (by rw [hv0];rfl)

/-- On the ORIGINAL full edge, every sufficiently small signed bank/circle
crossing lying in the actual open layer and outside the other closed
obstacles has a constructed chart on the frontier of the SAME inner region.
The derivative, bank side and corner chart are all derived. Other obstacles
are only excluded by ordinary point nonmembership, not a local-germ premise. -/
theorem actual_inner_strip_disk_small_circle_corner_charts
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h ∈ Ioc 0 η,∀ sign : Bool,∀ t ∈ Icc a b,
        inverseAxisBank e d (if sign then h else -h) t ∈ sphere (inverseAxisBank e d 0 a) ρ →
        let x := inverseAxisBank e d (if sign then h else -h) t
        ∀ W K : Set ℂ,IsOpen W → x ∈ W → IsClosed K → x ∉ K →
        let A := W \ (axisClosedStrip e d a b h ∪ closedBall (inverseAxisBank e d 0 a) ρ ∪ K)
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ A ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier A ↔ (q z).im = 0) ∧ x ∈ frontier A := by
  obtain ⟨R,hR,hdata⟩ := actual_whole_axis_strip_small_circle_corner_charts e hei hd hab htarget
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,hη,hcorners⟩ := hdata ρ hρ
  refine ⟨η,hη,?_⟩
  intro h hh sign t ht hs
  dsimp only
  intro W K hW hxW hK hxK
  obtain ⟨q,hxq,hq0,hqU,_⟩ := hcorners h hh sign t ht hs
  have hset : (W ∩ (axisClosedStrip e d a b h ∪ closedBall (inverseAxisBank e d 0 a) ρ)ᶜ) \ K =
      W \ (axisClosedStrip e d a b h ∪ closedBall (inverseAxisBank e d 0 a) ρ ∪ K) := by
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff,mem_union,not_or]
    tauto
  simpa only [hset] using
    local_halfplane_chart_after_closed_obstacle_exclusion hW hxW hK hxK q hxq hq0 hqU
end MCWDClassification
