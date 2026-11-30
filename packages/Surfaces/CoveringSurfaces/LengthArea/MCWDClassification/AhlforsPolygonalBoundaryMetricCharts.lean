module
public import MCWDClassification.AhlforsPolygonalCornerMetricCharts
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.PolygonalCrosscut

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- The source subdivision theorem makes any ACTUAL boundary point a
vertex without changing its polygon carrier, so the already checked metric
vertex chart applies at nonvertices as well. -/
theorem polygonalCircle_exists_point_bilipschitz_axis
    (J : PolygonalCircle) {p : ℂ}
    (hp : EremenkosConjecture.complexPlaneHomeomorph p ∈ J.carrier) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧
      ∀ z ∈ ball p r,EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier ↔ (e z).im = 0 := by
  obtain ⟨J',hcar,hvert,_⟩ := J.exists_refinement_vertex_zero hp
  obtain ⟨K,K',e,r,hr,he,hL,hLi,ha⟩ := polygonalCircle_exists_vertex_bilipschitz_axis J' 0
  have hc : planeComplexEquiv (J'.vertex 0) = p := by
    rw [hvert,polygon_planeComplexEquiv_complexPlaneHomeomorph]
  rw [hc] at he ha
  exact ⟨K,K',e,r,hr,he,hL,hLi,fun z hz => by simpa only [hcar] using ha z hz⟩

/-- At EVERY actual point of a finite polygonal Jordan frontier, derive
an occupied upper-half-plane global metric chart and exact frontier-axis
identity on an open neighbourhood. Conjugation selects the upper side while
preserving both metric bounds. -/
theorem finite_jordan_polygon_boundary_one_sided_bilipschitz_chart
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    {p : ℂ} (hp : p ∈ frontier U) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ p ∈ V ∧
      (∀ z ∈ V,z ∈ frontier U ↔ (e z).im = 0) ∧
      (∀ z ∈ V,z ∈ U ↔ 0 < (e z).im) := by
  classical
  have hp' := hp
  rw [hfront] at hp'
  obtain ⟨C,hCs,hpC⟩ := mem_iUnion₂.mp hp'
  obtain ⟨J,hcar⟩ := hpoly C hCs
  have hpJ : EremenkosConjecture.complexPlaneHomeomorph p ∈ J.carrier := by
    rw [hcar]
    exact mem_image_of_mem _ hpC
  obtain ⟨K,K',e,r,hr,he0,hL,hLi,ha⟩ := polygonalCircle_exists_point_bilipschitz_axis J hpJ
  have hg := finite_disjoint_closed_family_locally_eq_member s
    (fun C hC => (hJ C hC).isCompact.isClosed) hdis hCs hpC
  have haxis : ∀ᶠ z in 𝓝 p,z ∈ frontier U ↔ (e z).im = 0 := by
    filter_upwards [hg,isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz hzball
    have hc : EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier ↔ z ∈ C := by
      rw [hcar]
      exact EremenkosConjecture.complexPlaneHomeomorph.injective.mem_set_image
    rw [← hfront] at hz
    exact hz.trans (hc.symm.trans (ha z hzball))
  obtain ⟨V,hV,hpV,hside⟩ := finite_jordan_frontier_side_in_prescribed_im_axis
    hU hUc s hJ hdis hfront hp e he0 haxis
  obtain ⟨W,hWa,hW,hpW⟩ := _root_.mem_nhds_iff.mp haxis
  rcases hside with hneg | hpos
  · let R := Complex.conjLIE.toHomeomorph
    have hR : LipschitzWith 1 R := Complex.isometry_conj.lipschitzWith
    have hRi : LipschitzWith 1 R.symm := Complex.isometry_conj.lipschitzWith
    refine ⟨K,K',e.trans R,V ∩ W,?_,?_,?_,hV.inter hW,⟨hpV,hpW⟩,?_,?_⟩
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
  · exact ⟨K,K',e,V ∩ W,he0,hL,hLi,hV.inter hW,⟨hpV,hpW⟩,
      fun z hz => hWa hz.2,fun z hz => hpos z hz.1⟩

end MCWDClassification
