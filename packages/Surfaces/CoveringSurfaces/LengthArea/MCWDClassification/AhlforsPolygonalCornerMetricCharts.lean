module
public import MCWDClassification.AhlforsActualRayMetricNormalization
public import MCWDClassification.PolygonalVertexRayGerm
public import MCWDClassification.RegularOpenAxisSide
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Filter
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- The ACTUAL polygon witness produces a vertex chart with two proved
metric bounds and an exact carrier-axis germ. No ray or metric chart
certificate is an extra hypothesis. -/
theorem polygonalCircle_exists_vertex_bilipschitz_axis
    (J : PolygonalCircle) (i : ZMod J.n) :
    let p := planeComplexEquiv (J.vertex i)
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (r : ℝ),0 < r ∧ e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧
      ∀ z ∈ ball p r,EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier ↔ (e z).im = 0 := by
  let p := planeComplexEquiv (J.vertex i)
  let u : ℂ := J.outgoingDirection i
  let v : ℂ := J.incomingRayDirection i
  obtain ⟨hu,hv,huv⟩ := polygonalCircle_vertex_unit_directions J i
  obtain ⟨F,hF0,_,hFL,hFiL,hFa⟩ := exists_actual_unit_ray_bilipschitz_chart hu hv huv
  obtain ⟨r,hr,hg⟩ := polygonalCircle_exists_complex_vertex_ray_germ J
  let T := Homeomorph.addRight (-p)
  have hT : LipschitzWith 1 T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x+(-p)) (y+(-p)) ≤ 1*dist x y
    simp only [dist_eq_norm,one_mul]
    rw [show (x+(-p))-(y+(-p)) = x-y by abel]
  have hTi : LipschitzWith 1 T.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x-(-p)) (y-(-p)) ≤ 1*dist x y
    simp only [dist_eq_norm,one_mul]
    rw [show (x-(-p))-(y-(-p)) = x-y by abel]
  have hforward : ∃ K : NNReal,LipschitzWith K (T.trans F) := ⟨_,hFL.comp hT⟩
  have hback : ∃ K : NNReal,LipschitzWith K (T.trans F).symm := ⟨_,hTi.comp hFiL⟩
  obtain ⟨K,hL⟩ := hforward
  obtain ⟨K',hLi⟩ := hback
  refine ⟨K,K',T.trans F,r,hr,?_,hL,hLi,?_⟩
  · change F (p+(-p)) = 0
    rw [add_neg_cancel]
    exact hF0
  · intro z hz
    change EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier ↔ (F (z+(-p))).im = 0
    simpa only [sub_eq_add_neg] using (hg i z hz).trans (hFa (z-p)).symm

/-- Select the actual occupied side of a PRESERVED boundary chart. The
finite Jordan frontier derives exterior approach. Only its neighbourhood is
shrunk; the given global chart, and hence its metric bounds, stay unchanged. -/
theorem finite_jordan_frontier_side_in_prescribed_im_axis
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C) {p : ℂ} (hp : p ∈ frontier U)
    (e : ℂ ≃ₜ ℂ) (he0 : e p = 0)
    (haxis : ∀ᶠ w in 𝓝 p,w ∈ frontier U ↔ (e w).im = 0) :
    ∃ V : Set ℂ,IsOpen V ∧ p ∈ V ∧
      ((∀ w ∈ V,w ∈ U ↔ (e w).im < 0) ∨
       (∀ w ∈ V,w ∈ U ↔ 0 < (e w).im)) := by
  obtain ⟨W,hWsub,hWo,hpW⟩ := _root_.mem_nhds_iff.mp haxis
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := ((OpenPartialHomeomorph.ofSet W hWo).trans e.toOpenPartialHomeomorph).trans R.toOpenPartialHomeomorph
  have hpq : p ∈ q.source := ⟨⟨hpW,mem_univ _⟩,mem_univ _⟩
  have hzero : (q p).re = 0 := by
    change (Complex.I*e p).re = 0
    rw [he0,mul_zero,Complex.zero_re]
  have hqaxis : ∀ w ∈ q.source,w ∈ frontier U ↔ (q w).re = 0 := by
    intro w hw
    change w ∈ frontier U ↔ (Complex.I*e w).re = 0
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero,mem_ofPred_eq] using hWsub hw.1.1
  have hext : p ∉ interior (closure U) := by
    rw [interior_closure_eq_of_finite_jordan_frontier hU hUc s hJ hdis hfront]
    simpa only [hU.interior_eq] using hp.2
  obtain ⟨V,hV,hpV,_,hside⟩ := exists_one_sided_neighbourhood_of_frontier_axis hU q p hpq hzero hqaxis hext
  refine ⟨V,hV,hpV,?_⟩
  rcases hside with hleft | hright
  · right
    intro w hw
    have hh := hleft w hw
    change w ∈ U ↔ (Complex.I*e w).re < 0 at hh
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_lt_zero] using hh
  · left
    intro w hw
    have hh := hright w hw
    change w ∈ U ↔ 0 < (Complex.I*e w).re at hh
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_pos] using hh

/-- At each actual polygon vertex on an actual finite-Jordan target
frontier, derive BOTH metric bounds AND its actual one-sided domain
identification. The polygon carrier and domain are the original ones. -/
theorem finite_jordan_polygon_vertex_one_sided_bilipschitz_chart
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    {C : Set ℂ} (hCs : C ∈ s) (J : PolygonalCircle)
    (hcarrier : J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) (i : ZMod J.n) :
    let p := planeComplexEquiv (J.vertex i)
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ p ∈ V ∧
      ((∀ w ∈ V,w ∈ U ↔ (e w).im < 0) ∨
       (∀ w ∈ V,w ∈ U ↔ 0 < (e w).im)) := by
  let p := planeComplexEquiv (J.vertex i)
  let E := EremenkosConjecture.complexPlaneHomeomorph
  have hpE : E p = J.vertex i := by
    apply planeComplexEquiv.injective
    rw [polygon_planeComplexEquiv_complexPlaneHomeomorph]
  have hpC : p ∈ C := by
    have hpJ : E p ∈ J.carrier := hpE.symm ▸ J.vertex_mem_carrier i
    rw [hcarrier] at hpJ
    exact E.injective.mem_set_image.mp hpJ
  have hp : p ∈ frontier U := hfront ▸ mem_iUnion₂.mpr ⟨C,hCs,hpC⟩
  obtain ⟨K,K',e,r,hr,he0,hL,hLi,ha⟩ := polygonalCircle_exists_vertex_bilipschitz_axis J i
  have hg := finite_disjoint_closed_family_locally_eq_member s
    (fun C hC => (hJ C hC).isCompact.isClosed) hdis hCs hpC
  have haxis : ∀ᶠ w in 𝓝 p,w ∈ frontier U ↔ (e w).im = 0 := by
    filter_upwards [hg,isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw hwball
    have hc : E w ∈ J.carrier ↔ w ∈ C := by rw [hcarrier];exact E.injective.mem_set_image
    rw [←hfront] at hw
    exact hw.trans (hc.symm.trans (ha w hwball))
  obtain ⟨V,hV,hpV,hside⟩ := finite_jordan_frontier_side_in_prescribed_im_axis hU hUc s hJ hdis hfront hp e he0 haxis
  exact ⟨K,K',e,V,he0,hL,hLi,hV,hpV,hside⟩
end MCWDClassification
