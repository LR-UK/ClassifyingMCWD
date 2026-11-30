module
public import MCWDClassification.AnalyticParallelBankMetricControl
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The actual closed rectangle in the ORIGINAL edge chart. Its two long
sides are the same signed inverse-axis banks used in length accounting. -/
def axisClosedStrip (e : OpenPartialHomeomorph ℂ ℂ) (d a b h : ℝ) : Set ℂ :=
  (fun q : ℝ × ℝ => inverseAxisBank e d q.1 q.2) '' (Icc (-h) h ×ˢ Icc a b)

theorem axis_closed_strip_isCompact
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h : ℝ}
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target) :
    IsCompact (axisClosedStrip e d a b h) := by
  have hc : Continuous (fun q : ℝ × ℝ => inverseAxisOffsetCoord d q.1 q.2) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (e.symm.continuousOn.comp hc.continuousOn (fun q hq => htarget q.1 (abs_le.mpr hq.1) q.2 hq.2))

/-- Strict rectangle coordinates give interior points of the ACTUAL closed
strip. Openness follows from the original partial homeomorphism. -/
theorem axis_closed_strip_mem_interior
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b h k t : ℝ} (hd : d ≠ 0)
    (htarget : ∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target)
    (hk : |k| < h) (ht : t ∈ Ioo a b) :
    inverseAxisBank e d k t ∈ interior (axisClosedStrip e d a b h) := by
  let O : Set ℂ := {z | |z.re| < h ∧ a < z.im/d ∧ z.im/d < b}
  have hOo : IsOpen O :=
    (isOpen_lt (Complex.continuous_re.abs) continuous_const).inter
      ((isOpen_lt continuous_const (Complex.continuous_im.div_const d)).inter
        (isOpen_lt (Complex.continuous_im.div_const d) continuous_const))
  have hcoord (z : ℂ) : inverseAxisOffsetCoord d z.re (z.im/d) = z := by
    apply Complex.ext
    · simp only [inverseAxisOffsetCoord_re]
    · simp only [inverseAxisOffsetCoord_im]
      field_simp
  have hOt : O ⊆ e.target := by
    intro z hz
    rw [← hcoord z]
    exact htarget z.re hz.1.le (z.im/d) ⟨hz.2.1.le,hz.2.2.le⟩
  have hsub : e.symm '' O ⊆ axisClosedStrip e d a b h := by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨(w.re,w.im/d),⟨abs_le.mp hw.1.le,hw.2.1.le,hw.2.2.le⟩,?_⟩
    change e.symm (inverseAxisOffsetCoord d w.re (w.im/d)) = e.symm w
    rw [hcoord]
  apply interior_maximal hsub (e.isOpen_image_symm_of_subset_target hOo hOt)
  refine ⟨inverseAxisOffsetCoord d k t,?_,rfl⟩
  change |(inverseAxisOffsetCoord d k t).re| < h ∧
    a < (inverseAxisOffsetCoord d k t).im/d ∧ (inverseAxisOffsetCoord d k t).im/d < b
  simpa only [inverseAxisOffsetCoord_re,inverseAxisOffsetCoord_im,mul_div_cancel_left₀ t hd] using ⟨hk,ht⟩

/-- Actual closed strips shrink uniformly to the original full edge. Every
open original edge point lies in their interior, with no tube premise. -/
theorem exists_actual_axis_closed_strips
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
      IsCompact (axisClosedStrip e d a b h) ∧
      inverseAxisBank e d 0 '' Ioo a b ⊆ interior (axisClosedStrip e d a b h) ∧
      axisClosedStrip e d a b h ⊆ cthickening ε (inverseAxisBank e d 0 '' Icc a b) := by
  obtain ⟨η,hη,hcoord,hbanks,_⟩ := inverse_axis_parallel_banks_uniform_spherical_control e hei hd htarget hε
  refine ⟨η,hη,?_⟩
  intro h hh
  have ht : ∀ k : ℝ,|k| ≤ h → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d k t ∈ e.target :=
    fun k hk => hcoord k (hk.trans hh.2)
  refine ⟨axis_closed_strip_isCompact e ht,?_,?_⟩
  · rintro z ⟨t,htt,rfl⟩
    exact axis_closed_strip_mem_interior e hd ht (by simpa using hh.1) htt
  · rintro z ⟨⟨k,t⟩,hkt,rfl⟩
    have hkη : |k| ≤ η := (abs_le.mpr hkt.1).trans hh.2
    have hdist := ((hbanks k hkη).2.2 t hkt.2).2.2.1
    exact mem_cthickening_of_dist_le _ _ ε _ ⟨t,hkt.2,rfl⟩ hdist.le
end MCWDClassification
