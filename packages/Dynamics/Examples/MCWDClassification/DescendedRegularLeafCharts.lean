module
public import MCWDClassification.RegularLeafRealChart
public import MCWDClassification.LocalLeafChartDescent

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A regular holomorphic potential upstairs gives a real chart on its
connected level leaf downstairs through a local covering chart. -/
theorem exists_descended_regular_leaf_real_chart
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph ℂ Y)
    (q : ℂ → ℂ) (u : Y → ℝ) (z : ℂ) (hz : z ∈ e.source)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hrel : ∀ a ∈ e.source, u (e a) = (q a).im) :
    ∃ V : Set Y, IsOpen V ∧ e z ∈ V ∧
      ∃ W : Set ℝ, IsOpen W ∧ Nonempty (↥(levelComponent u (e z) ∩ V) ≃ₜ W) := by
  obtain ⟨A, hAo, hzA, hAs, hp⟩ :=
    exists_regular_potential_leaf_plaques q z hq hd e.source e.open_source hz
  obtain ⟨B, hBo, hzB, hBA, hc, W, hWo, ⟨hchart⟩⟩ :=
    exists_regular_leaf_real_chart q z hq hd A hAo hzA
  have hf : levelComponent (fun a => (q a).im) z ∩ B =
      {a | (q a).im = (q z).im} ∩ B := by
    calc
      _ = (levelComponent (fun a => (q a).im) z ∩ A) ∩ B := by
        rw [inter_assoc, inter_eq_right.mpr hBA]
      _ = ({a | (q a).im = (q z).im} ∩ A) ∩ B := by rw [(hp z hzA).1]
      _ = _ := by rw [inter_assoc, inter_eq_right.mpr hBA]
  let eB := e.restr B
  have hs : eB.source = B := by
    rw [e.restr_source' B hBo]
    exact inter_eq_right.mpr (hBA.trans hAs)
  have hzS : z ∈ eB.source := hs.symm ▸ hzB
  have hrelation : ∀ a ∈ eB.source, u (eB a) = (q a).im := by
    intro a ha
    exact hrel a (hAs (hBA (hs ▸ ha)))
  have hconn : IsPreconnected ({a | (q a).im = (q z).im} ∩ eB.source) := by
    rw [hs, ← hf]
    exact hc
  let H := localLevelComponentHomeomorph eB (fun a => (q a).im) u z hzS hrelation hconn
  have heq : levelComponent (fun a => (q a).im) z ∩ eB.source =
      levelComponent (fun a => (q a).im) z ∩ B := by rw [hs]
  refine ⟨eB.target, eB.open_target, eB.map_source hzS, W, hWo, ?_⟩
  exact ⟨H.symm.trans ((Homeomorph.setCongr heq).trans hchart)⟩

end MCWDClassification
