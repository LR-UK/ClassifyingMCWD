module
public import MCWDClassification.TwoSegmentInteriorCornerCharts
public import MCWDClassification.PolygonalArcComplexVertexData
@[expose] public section
noncomputable section
open Set Filter Function Schoenflies
open scoped Topology
namespace MCWDClassification
/-- The existing actual two-segment corner chart in the SAME physical
complex coordinates. Only literal segments and their true intersection
are supplied; no chart or polygonal replacement is assumed. -/
theorem complex_two_segment_corner_axis_coordinate
    {S : Set ℂ} (p a b : ℂ) (hpa : p ≠ a) (hpb : p ≠ b)
    (hinter : segment ℝ p a ∩ segment ℝ p b = {p})
    (hgerm : ∀ᶠ w in 𝓝 p,w ∈ S ↔ w ∈ segment ℝ p a ∪ segment ℝ p b) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,p ∈ e.source ∧ e p = 0 ∧
      ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0 := by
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
  obtain ⟨e,hpe,he0,hea⟩ := exists_two_segment_corner_axis_coordinate (H p) (H a) (H b)
    (H.injective.ne hpa) (H.injective.ne hpb) hmeet hg
  exact ⟨e,hpid ▸ hpe,hpid ▸ he0,hea⟩
end MCWDClassification
