module
public import MCWDClassification.RegularLeafRealChart

@[expose] public section
open Set Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A regular complex potential gives a local chart for any selected
coordinate region, with independently prescribed source and target neighbourhoods. -/
theorem exists_regular_coordinate_region_chart
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (U T S : Set ℂ) (hU : IsOpen U) (hzU : z ∈ U)
    (hT : IsOpen T) (hzT : q z ∈ T) :
    ∃ V W : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      IsOpen W ∧ W ⊆ T ∧
      ∃ e : ↥(q ⁻¹' S ∩ V) ≃ₜ ↥(W ∩ S), ∀ x, (e x : ℂ) = q x := by
  have hstrict := hq.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hstrict.toOpenPartialHomeomorph q
  let f := e.restr U
  have hfz : z ∈ f.source := by
    rw [e.restr_source' U hU]
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hzU⟩
  have hfq : ∀ x, f x = q x := fun _ => rfl
  let V := f.source ∩ f ⁻¹' T
  let W := f.target ∩ T
  have hV : IsOpen V := f.isOpen_inter_preimage hT
  have hVU : V ⊆ U := by
    intro x hx
    have hs := hx.1
    rw [e.restr_source' U hU] at hs
    exact hs.2
  have him : f '' (q ⁻¹' S ∩ V) = W ∩ S := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxV⟩, rfl⟩
      exact ⟨⟨f.map_source hxV.1, hxV.2⟩, hxS⟩
    · rintro ⟨⟨hyf, hyT⟩, hyS⟩
      refine ⟨f.symm y, ⟨?_, f.map_target hyf, ?_⟩, f.right_inv hyf⟩
      · change q (f.symm y) ∈ S
        rw [← hfq, f.right_inv hyf]
        exact hyS
      · change f (f.symm y) ∈ T
        rw [f.right_inv hyf]
        exact hyT
  exact ⟨V, W, hV, ⟨hfz, hzT⟩, hVU, f.open_target.inter hT,
    inter_subset_right, f.homeomorphOfImageSubsetSource (fun x hx => hx.2.1) him,
    fun _ => rfl⟩

/-- At the lower endpoint, a regular closed band has a local closed
half-plane chart. The upper endpoint is excluded by the target neighbourhood. -/
theorem exists_regular_lower_band_chart
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    {a b : ℝ} (hab : a < b) (hz : (q z).im = a)
    (U : Set ℂ) (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ V W : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      ∃ e : ↥({x | a ≤ (q x).im ∧ (q x).im ≤ b} ∩ V) ≃ₜ
        ↥(W ∩ {w | a ≤ w.im}), ∀ x, (e x : ℂ) = q x := by
  obtain ⟨V, W, hV, hzV, hVU, hW, hWT, e, he⟩ :=
    exists_regular_coordinate_region_chart q z hq hd U {w | w.im < b}
      {w | a ≤ w.im ∧ w.im ≤ b} hU hzU
      (isOpen_lt Complex.continuous_im continuous_const) (by simpa [hz] using hab)
  have heq : W ∩ {w | a ≤ w.im ∧ w.im ≤ b} = W ∩ {w | a ≤ w.im} := by
    ext w
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · exact fun h => ⟨h.1, h.2, (hWT h.1).le⟩
  exact ⟨V, W, hV, hzV, hVU, hW, e.trans (Homeomorph.setCongr heq), he⟩

/-- The analogous local half-plane chart at the upper endpoint. -/
theorem exists_regular_upper_band_chart
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    {a b : ℝ} (hab : a < b) (hz : (q z).im = b)
    (U : Set ℂ) (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ V W : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsOpen W ∧
      ∃ e : ↥({x | a ≤ (q x).im ∧ (q x).im ≤ b} ∩ V) ≃ₜ
        ↥(W ∩ {w | w.im ≤ b}), ∀ x, (e x : ℂ) = q x := by
  obtain ⟨V, W, hV, hzV, hVU, hW, hWT, e, he⟩ :=
    exists_regular_coordinate_region_chart q z hq hd U {w | a < w.im}
      {w | a ≤ w.im ∧ w.im ≤ b} hU hzU
      (isOpen_lt continuous_const Complex.continuous_im) (by simpa [hz] using hab)
  have heq : W ∩ {w | a ≤ w.im ∧ w.im ≤ b} = W ∩ {w | w.im ≤ b} := by
    ext w
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, (hWT h.1).le, h.2⟩
  exact ⟨V, W, hV, hzV, hVU, hW, e.trans (Homeomorph.setCongr heq), he⟩

end MCWDClassification
