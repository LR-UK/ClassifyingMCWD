module
public import MCWDClassification.AhlforsPolygonalBoundaryMetricCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology NNReal
namespace MCWDClassification
/-- A retained ACTUAL global bilipschitz boundary germ on a genuine finite
Jordan domain derives its occupied upper-half-plane chart. Only a window
is shrunk; optional conjugation preserves BOTH original metric bounds. -/
theorem finite_jordan_occupied_bilipschitz_chart_of_global_germ
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C) {p : ℂ} (hp : p ∈ frontier U)
    (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (he0 : e p = 0)
    (hL : LipschitzWith K e) (hLi : LipschitzWith K' e.symm)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ frontier U ↔ (e z).im = 0) :
    ∃ (c : ℂ ≃ₜ ℂ) (V : Set ℂ),c p = 0 ∧ LipschitzWith K c ∧ LipschitzWith K' c.symm ∧
      IsOpen V ∧ p ∈ V ∧ (∀ z ∈ V,z ∈ frontier U ↔ (c z).im = 0) ∧
      ∀ z ∈ V,z ∈ U ↔ 0 < (c z).im := by
  obtain ⟨V,hV,hpV,hside⟩ := finite_jordan_frontier_side_in_prescribed_im_axis
    hU hUc s hJ hdis hfront hp e he0 hgerm
  obtain ⟨W,hWa,hW,hpW⟩ := _root_.mem_nhds_iff.mp hgerm
  rcases hside with hneg | hpos
  · let R := Complex.conjLIE.toHomeomorph
    have hR : LipschitzWith 1 R := Complex.isometry_conj.lipschitzWith
    have hRi : LipschitzWith 1 R.symm := Complex.isometry_conj.lipschitzWith
    refine ⟨e.trans R,V ∩ W,?_,?_,?_,hV.inter hW,⟨hpV,hpW⟩,?_,?_⟩
    · change star (e p) = 0
      rw [he0,star_zero]
    · change LipschitzWith K (R ∘ e)
      simpa only [one_mul] using hR.comp hL
    · change LipschitzWith K' (e.symm ∘ R.symm)
      simpa only [mul_one] using hLi.comp hRi
    · intro z hz
      change z ∈ frontier U ↔ -(e z).im = 0
      have hh : z ∈ frontier U ↔ (e z).im = 0 := hWa hz.2
      simpa only [neg_eq_zero] using hh
    · intro z hz
      change z ∈ U ↔ 0 < -(e z).im
      simpa only [neg_pos] using hneg z hz.1
  · exact ⟨e,V ∩ W,he0,hL,hLi,hV.inter hW,⟨hpV,hpW⟩,
      fun z hz => hWa hz.2,fun z hz => hpos z hz.1⟩
end MCWDClassification
