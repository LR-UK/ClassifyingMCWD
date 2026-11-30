module
public import MCWDClassification.TwoSegmentInteriorCornerCharts
public import MCWDClassification.AhlforsPolygonalCornerMetricCharts
public import MCWDClassification.ComplexTwoSegmentCornerAxis
@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle
namespace MCWDClassification
/-- Retain the SAME global two-ray chart and BOTH proved Lipschitz bounds
from the existing literal two-segment corner proof. No global metric chart
is supplied. The real-axis normalization matches Ahlfors metric windows. -/
theorem native_two_segment_germ_bilipschitz_im_axis
    {S : Set ℂ} (p a b : Schoenflies.Plane) (hpa : p ≠ a) (hpb : p ≠ b)
    (hinter : segment ℝ p a ∩ segment ℝ p b = {p})
    (hgerm : ∀ᶠ w in 𝓝 (planeComplexEquiv p),w ∈ S ↔
      EremenkosConjecture.complexPlaneHomeomorph w ∈ segment ℝ p a ∪ segment ℝ p b) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e (planeComplexEquiv p) = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ planeComplexEquiv p ∈ V ∧
      ∀ w ∈ V,w ∈ S ↔ (e w).im = 0 := by
  let u : Circle := complexDirection (planeComplexEquiv (a-p))
    (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpa.symm))
  let v : Circle := complexDirection (planeComplexEquiv (b-p))
    (by simpa using planeComplexEquiv.injective.ne (sub_ne_zero.mpr hpb.symm))
  obtain ⟨F,hF0,_hformula,hFL,hFiL,hFa⟩ := exists_actual_unit_ray_bilipschitz_chart
    (Circle.norm_coe u) (Circle.norm_coe v) (two_segment_corner_directions_ne hpa hpb hinter)
  let r := min ‖a-p‖ ‖b-p‖
  have hr : 0 < r := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpa.symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm))
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp hgerm
  let V := O ∩ ball (planeComplexEquiv p) r
  let T := Homeomorph.addRight (-planeComplexEquiv p)
  have hT : LipschitzWith 1 T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x+(-planeComplexEquiv p)) (y+(-planeComplexEquiv p)) ≤ 1*dist x y
    simp only [dist_eq_norm,one_mul]
    rw [show (x+(-planeComplexEquiv p))-(y+(-planeComplexEquiv p)) = x-y by abel]
  have hTi : LipschitzWith 1 T.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x-(-planeComplexEquiv p)) (y-(-planeComplexEquiv p)) ≤ 1*dist x y
    simp only [dist_eq_norm,one_mul]
    rw [show (x-(-planeComplexEquiv p))-(y-(-planeComplexEquiv p)) = x-y by abel]
  refine ⟨_,_,T.trans F,V,?_,hFL.comp hT,hTi.comp hFiL,hOo.inter isOpen_ball,⟨hpO,mem_ball_self hr⟩,?_⟩
  · change F (planeComplexEquiv p+(-planeComplexEquiv p)) = 0
    rw [add_neg_cancel,hF0]
  · intro w hw
    have hwball : EremenkosConjecture.complexPlaneHomeomorph w ∈ ball p r := by
      rw [mem_ball,←planeComplexEquiv.dist_map,polygon_planeComplexEquiv_complexPlaneHomeomorph]
      exact hw.2
    have hsegA := segment_iff_unit_ray_of_dist_lt hpa (min_le_left ‖a-p‖ ‖b-p‖) (mem_ball.mp hwball)
    have hsegB := segment_iff_unit_ray_of_dist_lt hpb (min_le_right ‖a-p‖ ‖b-p‖) (mem_ball.mp hwball)
    have hOw : w ∈ S ↔ EremenkosConjecture.complexPlaneHomeomorph w ∈ segment ℝ p a ∪ segment ℝ p b := hO hw.1
    have hS : w ∈ S ↔ (F (w-planeComplexEquiv p)).im = 0 := by
      rw [hOw,mem_union,hsegA,hsegB]
      simpa only [u,v,map_sub,polygon_planeComplexEquiv_complexPlaneHomeomorph] using (hFa (w-planeComplexEquiv p)).symm
    change w ∈ S ↔ (F (w+(-planeComplexEquiv p))).im = 0
    simpa only [sub_eq_add_neg] using hS
/-- The retained global metric chart in original physical complex
coordinates, derived from the actual two-segment germ. -/
theorem complex_two_segment_germ_bilipschitz_im_axis
    {S : Set ℂ} (p a b : ℂ) (hpa : p ≠ a) (hpb : p ≠ b)
    (hinter : segment ℝ p a ∩ segment ℝ p b = {p})
    (hgerm : ∀ᶠ w in 𝓝 p,w ∈ S ↔ w ∈ segment ℝ p a ∪ segment ℝ p b) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ p ∈ V ∧
      ∀ w ∈ V,w ∈ S ↔ (e w).im = 0 := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  have hpre (v : ℂ) : H ⁻¹' segment ℝ (H p) (H v) = segment ℝ p v := by
    have hh := complexPlaneHomeomorph_preimage_segment (H p) (H v)
    change H ⁻¹' segment ℝ (H p) (H v) = segment ℝ (H.symm (H p)) (H.symm (H v)) at hh
    simpa only [H.symm_apply_apply] using hh
  have hmeet : segment ℝ (H p) (H a) ∩ segment ℝ (H p) (H b) = {H p} := by
    ext z
    obtain ⟨w,rfl⟩ := H.surjective z
    have hwa := Set.ext_iff.mp (hpre a) w
    have hwb := Set.ext_iff.mp (hpre b) w
    change (H w ∈ segment ℝ (H p) (H a)) ↔ w ∈ segment ℝ p a at hwa
    change (H w ∈ segment ℝ (H p) (H b)) ↔ w ∈ segment ℝ p b at hwb
    change (H w ∈ segment ℝ (H p) (H a) ∧ H w ∈ segment ℝ (H p) (H b)) ↔ H w = H p
    rw [hwa,hwb,H.injective.eq_iff,←Set.mem_inter_iff,hinter,mem_singleton_iff]
  have hpid : LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (H p) = p :=
    polygon_planeComplexEquiv_complexPlaneHomeomorph p
  have hg : ∀ᶠ w in 𝓝 (LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle.planeComplexEquiv (H p)),
      w ∈ S ↔ H w ∈ segment ℝ (H p) (H a) ∪ segment ℝ (H p) (H b) := by
    rw [hpid]
    filter_upwards [hgerm] with w hw
    have hwa := Set.ext_iff.mp (hpre a) w
    have hwb := Set.ext_iff.mp (hpre b) w
    exact hw.trans (or_congr hwa.symm hwb.symm)
  obtain ⟨K,K',e,V,he0,hL,hLi,hVo,hpV,hea⟩ := native_two_segment_germ_bilipschitz_im_axis (H p) (H a) (H b)
    (H.injective.ne hpa) (H.injective.ne hpb) hmeet hg
  exact ⟨K,K',e,V,hpid ▸ he0,hL,hLi,hVo,hpid ▸ hpV,hea⟩
end MCWDClassification
