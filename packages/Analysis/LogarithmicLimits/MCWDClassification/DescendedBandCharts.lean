module
public import MCWDClassification.RegularBandCharts
public import MCWDClassification.LocalLeafChartDescent

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Matching coordinate regions are identified by a local covering chart. -/
def localCoordinateRegionHomeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (u : X → Z) (v : Y → Z) (S : Set Z)
    (hrel : ∀ x ∈ e.source, v (e x) = u x) :
    ↥(u ⁻¹' S ∩ e.source) ≃ₜ ↥(v ⁻¹' S ∩ e.target) where
  toFun x := ⟨e x, by simpa only [mem_preimage, hrel x x.property.2] using x.property.1,
    e.map_source x.property.2⟩
  invFun y := ⟨e.symm y, by
    refine ⟨?_, e.map_target y.property.2⟩
    change u (e.symm y) ∈ S
    rw [← hrel (e.symm y) (e.map_target y.property.2), e.right_inv y.property.2]
    exact y.property.1⟩
  left_inv x := Subtype.ext (e.left_inv x.property.2)
  right_inv y := Subtype.ext (e.right_inv y.property.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => y.property.2)

/-- Transfer the lower regular band chart through a local covering,
inside any prescribed surface neighbourhood and preserving the scalar coordinate. -/
theorem exists_descended_regular_lower_band_chart
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph ℂ Y)
    (q : ℂ → ℂ) (u : Y → ℝ) (z : ℂ) (hz : z ∈ e.source)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hrel : ∀ w ∈ e.source, u (e w) = (q w).im)
    {a b : ℝ} (hab : a < b) (hze : u (e z) = a)
    (U : Set Y) (hU : IsOpen U) (hzU : e z ∈ U) :
    ∃ V : Set Y, IsOpen V ∧ e z ∈ V ∧ V ⊆ U ∧
      ∃ W : Set ℂ, IsOpen W ∧
        ∃ H : ↥({y | a ≤ u y ∧ u y ≤ b} ∩ V) ≃ₜ ↥(W ∩ {w | a ≤ w.im}),
          ∀ y, (H y : ℂ).im = u y := by
  have hzq : (q z).im = a := (hrel z hz).symm.trans hze
  obtain ⟨B, W, hB, hzB, hBs, hW, H, hH⟩ :=
    exists_regular_lower_band_chart q z hq hd hab hzq
      (e.source ∩ e ⁻¹' U) (e.isOpen_inter_preimage hU) ⟨hz, hzU⟩
  let f := e.restr B
  have hs : f.source = B := by
    rw [e.restr_source' B hB]
    exact inter_eq_right.mpr (fun x hx => (hBs hx).1)
  have hrelf : ∀ x ∈ f.source, u (f x) = (q x).im := by
    intro x hx
    exact hrel x (hBs (hs ▸ hx)).1
  let L := localCoordinateRegionHomeomorph f (fun x => (q x).im) u (Icc a b) hrelf
  have heq : (fun x => (q x).im) ⁻¹' Icc a b ∩ f.source =
      {x | a ≤ (q x).im ∧ (q x).im ≤ b} ∩ B := by rw [hs]; rfl
  let C := L.symm.trans ((Homeomorph.setCongr heq).trans H)
  refine ⟨f.target, f.open_target, f.map_source (hs.symm ▸ hzB), ?_, W, hW, C, ?_⟩
  · intro y hy
    have hx := hBs (hs ▸ f.map_target hy)
    have he : e (f.symm y) = y := f.right_inv hy
    simpa only [mem_preimage, he] using hx.2
  · intro y
    have hc : (C y : ℂ) = q (f.symm y) := hH ((Homeomorph.setCongr heq) (L.symm y))
    exact (congrArg Complex.im hc).trans
      ((hrelf (f.symm y) (f.map_target y.property.2)).symm.trans
        (congrArg u (f.right_inv y.property.2)))

/-- Transfer the upper regular band chart through a local covering,
inside any prescribed surface neighbourhood and preserving the scalar coordinate. -/
theorem exists_descended_regular_upper_band_chart
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph ℂ Y)
    (q : ℂ → ℂ) (u : Y → ℝ) (z : ℂ) (hz : z ∈ e.source)
    (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (hrel : ∀ w ∈ e.source, u (e w) = (q w).im)
    {a b : ℝ} (hab : a < b) (hze : u (e z) = b)
    (U : Set Y) (hU : IsOpen U) (hzU : e z ∈ U) :
    ∃ V : Set Y, IsOpen V ∧ e z ∈ V ∧ V ⊆ U ∧
      ∃ W : Set ℂ, IsOpen W ∧
        ∃ H : ↥({y | a ≤ u y ∧ u y ≤ b} ∩ V) ≃ₜ ↥(W ∩ {w | w.im ≤ b}),
          ∀ y, (H y : ℂ).im = u y := by
  have hzq : (q z).im = b := (hrel z hz).symm.trans hze
  obtain ⟨B, W, hB, hzB, hBs, hW, H, hH⟩ :=
    exists_regular_upper_band_chart q z hq hd hab hzq
      (e.source ∩ e ⁻¹' U) (e.isOpen_inter_preimage hU) ⟨hz, hzU⟩
  let f := e.restr B
  have hs : f.source = B := by
    rw [e.restr_source' B hB]
    exact inter_eq_right.mpr (fun x hx => (hBs hx).1)
  have hrelf : ∀ x ∈ f.source, u (f x) = (q x).im := by
    intro x hx
    exact hrel x (hBs (hs ▸ hx)).1
  let L := localCoordinateRegionHomeomorph f (fun x => (q x).im) u (Icc a b) hrelf
  have heq : (fun x => (q x).im) ⁻¹' Icc a b ∩ f.source =
      {x | a ≤ (q x).im ∧ (q x).im ≤ b} ∩ B := by rw [hs]; rfl
  let C := L.symm.trans ((Homeomorph.setCongr heq).trans H)
  refine ⟨f.target, f.open_target, f.map_source (hs.symm ▸ hzB), ?_, W, hW, C, ?_⟩
  · intro y hy
    have hx := hBs (hs ▸ f.map_target hy)
    have he : e (f.symm y) = y := f.right_inv hy
    simpa only [mem_preimage, he] using hx.2
  · intro y
    have hc : (C y : ℂ) = q (f.symm y) := hH ((Homeomorph.setCongr heq) (L.symm y))
    exact (congrArg Complex.im hc).trans
      ((hrelf (f.symm y) (f.map_target y.property.2)).symm.trans
        (congrArg u (f.right_inv y.property.2)))

end MCWDClassification
