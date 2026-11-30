module
public import MCWDClassification.AhlforsStraightCrosscut
public import MCWDClassification.AhlforsSphericalChartMetric

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace MCWDClassification

/-- The source crosscut closed by the ACTUAL inverse image of its chart's
straight chord. No source area bound or separator is part of this definition. -/
def chartCrosscutBoundary (e : ℂ ≃ₜ ℂ) {p q : ℂ} (γ : Path p q) : Set ℂ :=
  range γ ∪ e.symm '' range (Path.segment (e p) (e q))

/-- The actual source boundary maps exactly to the chord-closed image crosscut. -/
theorem image_chartCrosscutBoundary (e : ℂ ≃ₜ ℂ) {p q : ℂ} (γ : Path p q) :
    e '' chartCrosscutBoundary e γ = straightCrosscutBoundary (γ.map e.continuous) := by
  have ha : e '' range γ = range (γ.map e.continuous) := by
    rw [← range_comp]
    rfl
  simp only [chartCrosscutBoundary,image_union,image_image,e.apply_symm_apply,
    ha,straightCrosscutBoundary]
  congr 1
  exact image_id _

/-- The inverse Lipschitz bound pulls back the actual small image boundary
into a source ball. Filling comparison then controls every enclosed component. -/
theorem chartCrosscut_fill_subset_closedBall {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L : ℝ} (hK : LipschitzWith K e.symm)
    (hL : 0 ≤ L)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L) :
    ComplexApproximation.fill (chartCrosscutBoundary e γ) ⊆ closedBall p ((K:ℝ)*L) := by
  let δ := γ.map e.continuous
  have hr : range δ ⊆ closedBall (e p) L := by
    rintro z ⟨t,rfl⟩
    have he := (eVariationOn.edist_le δ (mem_univ t) (mem_univ 0)).trans hvar
    rw [δ.source,edist_dist] at he
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp he
  have hs : range (Path.segment (e p) (e q)) ⊆ closedBall (e p) L := by
    rw [Path.range_segment]
    exact (convex_closedBall (e p) L).segment_subset
      (hr ⟨0,δ.source⟩) (hr ⟨1,δ.target⟩)
  have hi : e '' chartCrosscutBoundary e γ ⊆ closedBall (e p) L := by
    rw [image_chartCrosscutBoundary]
    exact union_subset hr hs
  apply fill_subset_closedBall_of_subset
  intro z hz
  have hd : dist (e z) (e p) ≤ L := hi ⟨z,hz,rfl⟩
  have hb := hK.dist_le_mul (e z) (e p)
  simp only [e.symm_apply_apply] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)

/-- Actual source filled-cap area, controlled solely by chart-image arc
variation and inverse metric distortion. No general area-transport theorem is used. -/
theorem chartCrosscut_fill_area_le {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L : ℝ} (hK : LipschitzWith K e.symm)
    (hL : 0 ≤ L)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (chartCrosscutBoundary e γ)) ≤
      ENNReal.ofReal ((K:ℝ)*L)^2 * NNReal.pi :=
  (measure_mono (chartCrosscut_fill_subset_closedBall hK hL hvar)).trans_eq
    (Complex.volume_closedBall p ((K:ℝ)*L))

/-- Fixed-scale linear source area control, with explicit squared inverse
Lipschitz constant and only the original image-crosscut length charged. -/
theorem chartCrosscut_fill_area_linear {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L d : ℝ} (hK : LipschitzWith K e.symm)
    (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (chartCrosscutBoundary e γ)) ≤
      ENNReal.ofReal ((K:ℝ)^2*d*L) * NNReal.pi := by
  apply (chartCrosscut_fill_area_le hK hL hvar).trans
  have he : ENNReal.ofReal ((K:ℝ)*L)^2 = ENNReal.ofReal (((K:ℝ)*L)^2) := by
    rw [ENNReal.ofReal_pow (mul_nonneg K.coe_nonneg hL)]
  rw [he]
  gcongr
  have hh := mul_le_mul_of_nonneg_right hLd hL
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (K:ℝ))]

/-- Ordinary geometric conditions on the image arc give a genuine source
Jordan boundary by the existing homeomorphic Jordan invariance theorem. -/
theorem chartCrosscutBoundary_isJordanCurve {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} (hp : (e p).im = 0) (hq : (e q).im = 0)
    (hγ : Function.Injective γ)
    (hupper : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im) :
    TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) := by
  apply (TauCeti.isJordanCurve_image_homeomorph_iff e).mp
  rw [image_chartCrosscutBoundary]
  exact straightCrosscutBoundary_isJordanCurve hp hq (e.injective.comp hγ) hupper

/-- The same actual source cap has controlled unit-sphere area, using the
already checked universal upper bound4 on the spherical area density. -/
theorem chartCrosscut_spherical_fill_area_linear {e : ℂ ≃ₜ ℂ} {p q : ℂ}
    {γ : Path p q} {K : ℝ≥0} {L d : ℝ} (hK : LipschitzWith K e.symm)
    (hL : 0 ≤ L) (hLd : L ≤ d)
    (hvar : eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal L) :
    (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
      ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * (ENNReal.ofReal ((K:ℝ)^2*d*L) * NNReal.pi) :=
  (spherical_chart_area_le_four_volume _).trans
    (mul_le_mul' le_rfl (chartCrosscut_fill_area_linear hK hL hLd hvar))

end MCWDClassification
