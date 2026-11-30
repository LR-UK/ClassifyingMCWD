module
public import MCWDClassification.AhlforsActualRayMetricNormalization
public import MCWDClassification.PolygonalVertexRayGerm
public import MCWDClassification.TopologicalAxisCoordinateGerms

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification

/-- Two genuine nondegenerate segment branches meeting only at their common
vertex have DISTINCT actual outward unit directions. No smoothness at the
vertex or angle/direction certificate is assumed. -/
theorem two_segment_corner_directions_ne
    {p a b : Schoenflies.Plane} (hpa : p ≠ a) (hpb : p ≠ b)
    (hinter : segment ℝ p a ∩ segment ℝ p b = {p}) :
    (complexDirection (planeComplexEquiv (a-p))
      (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpa.symm)) : ℂ) ≠
    (complexDirection (planeComplexEquiv (b-p))
      (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpb.symm)) : ℂ) := by
  intro he
  have ha : a-p ≠ 0 := sub_ne_zero.mpr hpa.symm
  have hb : b-p ≠ 0 := sub_ne_zero.mpr hpb.symm
  have hnorm := normalized_eq_of_complexDirection_eq ha hb (Circle.ext he)
  obtain ⟨q,hq,hqa,hqb⟩ := exists_nonzero_mem_segments_of_normalized_eq ha hb hnorm
  have hqa' : p+q ∈ segment ℝ p a := by
    simpa only [add_sub_cancel] using (add_mem_segment_of_mem_segment_zero (p := p) hqa)
  have hqb' : p+q ∈ segment ℝ p b := by
    simpa only [add_sub_cancel] using (add_mem_segment_of_mem_segment_zero (p := p) hqb)
  have heq : p+q = p := mem_singleton_iff.mp (hinter ▸ ⟨hqa',hqb'⟩)
  exact hq (add_left_cancel (show p+q = p+0 by simpa using heq))

/-- An ordinary actual TWO-SEGMENT corner germ yields an ambient
TOPOLOGICAL full-axis coordinate, including a straight-through vertex.
This is a real-line corner, not a half-line endpoint or an analytic chart. -/
theorem exists_two_segment_corner_axis_coordinate
    {S : Set ℂ} (p a b : Schoenflies.Plane) (hpa : p ≠ a) (hpb : p ≠ b)
    (hinter : segment ℝ p a ∩ segment ℝ p b = {p})
    (hgerm : ∀ᶠ w in 𝓝 (planeComplexEquiv p),w ∈ S ↔
      EremenkosConjecture.complexPlaneHomeomorph w ∈ segment ℝ p a ∪ segment ℝ p b) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,planeComplexEquiv p ∈ e.source ∧
      e (planeComplexEquiv p) = 0 ∧ ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0 := by
  let u : Circle := complexDirection (planeComplexEquiv (a-p))
    (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpa.symm))
  let v : Circle := complexDirection (planeComplexEquiv (b-p))
    (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpb.symm))
  obtain ⟨F,hF0,_,_,_,hFa⟩ := exists_actual_unit_ray_bilipschitz_chart
    (Circle.norm_coe u) (Circle.norm_coe v) (two_segment_corner_directions_ne hpa hpb hinter)
  let r := min ‖a-p‖ ‖b-p‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpa.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp hgerm
  let V := O ∩ ball (planeComplexEquiv p) r
  let H := (Homeomorph.addRight (-planeComplexEquiv p)).trans F
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let e := (OpenPartialHomeomorph.ofSet V (hOo.inter isOpen_ball)).trans (H.trans R).toOpenPartialHomeomorph
  refine ⟨e,⟨⟨hpO,mem_ball_self hr⟩,mem_univ _⟩,?_,?_⟩
  · change Complex.I * F (planeComplexEquiv p + (-planeComplexEquiv p)) = 0
    rw [add_neg_cancel,hF0,mul_zero]
  · intro w hw
    have hwball : EremenkosConjecture.complexPlaneHomeomorph w ∈ ball p r := by
      rw [mem_ball,← planeComplexEquiv.dist_map,polygon_planeComplexEquiv_complexPlaneHomeomorph]
      exact hw.1.2
    have hsegA := segment_iff_unit_ray_of_dist_lt hpa (min_le_left ‖a-p‖ ‖b-p‖)
      (mem_ball.mp hwball)
    have hsegB := segment_iff_unit_ray_of_dist_lt hpb (min_le_right ‖a-p‖ ‖b-p‖)
      (mem_ball.mp hwball)
    have hOw : w ∈ S ↔ EremenkosConjecture.complexPlaneHomeomorph w ∈
        segment ℝ p a ∪ segment ℝ p b := hO hw.1.1
    have hS : w ∈ S ↔ (F (w-planeComplexEquiv p)).im = 0 := by
      rw [hOw,mem_union,hsegA,hsegB]
      simpa only [u,v,map_sub,polygon_planeComplexEquiv_complexPlaneHomeomorph] using
        (hFa (w-planeComplexEquiv p)).symm
    change w ∈ S ↔ (Complex.I * F (w+(-planeComplexEquiv p))).re = 0
    simpa only [sub_eq_add_neg,Complex.mul_re,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_sub,zero_add,neg_eq_zero] using hS

end MCWDClassification


