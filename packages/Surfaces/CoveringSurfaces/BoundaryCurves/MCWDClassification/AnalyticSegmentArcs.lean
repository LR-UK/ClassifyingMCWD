module
public import MCWDClassification.AnalyticArcCountableCharts
public import Mathlib.Analysis.Convex.Segment

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Complex
open scoped Topology
namespace MCWDClassification

/-- The identity conformal chart straightens the imaginary axis. -/
theorem hasRegularAnalyticArcAt_imaginary_axis_zero :
    FunctionTheory.HasRegularAnalyticArcAt {w : ℂ | w.re = 0} 0 := by
  refine ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _, ?_, ?_, rfl, ?_⟩
  · intro w _
    exact analyticAt_id
  · intro w _
    exact analyticAt_id
  · intro w _
    rfl

/-- A translated rotation supplies the actual conformal chart on a real
line. This uses the checked noncritical analytic-arc pullback theorem. -/
theorem hasRegularAnalyticArcAt_real_axis {p : ℂ} (hp : p.im = 0) :
    FunctionTheory.HasRegularAnalyticArcAt {w : ℂ | w.im = 0} p := by
  let q := fun w : ℂ => Complex.I * (w - p)
  have hq : AnalyticAt ℂ q p := analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have hd : deriv q p ≠ 0 := by
    apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hq).mp
    refine ⟨univ, univ_mem, ?_⟩
    intro x _ y _ hxy
    change Complex.I * (x - p) = Complex.I * (y - p) at hxy
    exact sub_left_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hxy)
  have htarget : FunctionTheory.HasRegularAnalyticArcAt {w : ℂ | w.re = 0} (q p) := by
    simpa only [q, sub_self, mul_zero] using hasRegularAnalyticArcAt_imaginary_axis_zero
  have hset : q ⁻¹' {w : ℂ | w.re = 0} = {w : ℂ | w.im = 0} := by
    ext w
    simp [q, Complex.mul_re, hp]
  simpa only [hset] using hasRegularAnalyticArcAt_preimage_noncritical hq hd htarget

/-- Membership in the actual complex unit segment, with its real
parameter bounds displayed. -/
theorem mem_complex_unit_segment_iff (w : ℂ) :
    w ∈ segment ℝ (0 : ℂ) 1 ↔ w.im = 0 ∧ w.re ∈ Icc (0 : ℝ) 1 := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa [AffineMap.lineMap_apply_module] using (show (0 : ℝ) = 0 ∧ t ∈ Icc (0 : ℝ) 1 from ⟨rfl, ht⟩)
  · rintro ⟨him, hre⟩
    refine ⟨w.re, hre, ?_⟩
    apply Complex.ext <;> simp [AffineMap.lineMap_apply_module, him]

/-- At each interior point the unit segment has the same germ as the real
axis; endpoint restrictions are retained explicitly. -/
theorem hasRegularAnalyticArcAt_complex_unit_segment {p : ℂ}
    (hp : p ∈ openSegment ℝ (0 : ℂ) 1) :
    FunctionTheory.HasRegularAnalyticArcAt (segment ℝ (0 : ℂ) 1) p := by
  obtain ⟨t, ht, htp⟩ := (openSegment_eq_image_lineMap ℝ (0 : ℂ) 1 ▸ hp)
  have hpim : p.im = 0 := by rw [← htp]; simp [AffineMap.lineMap_apply_module]
  have hpre : p.re ∈ Ioo (0 : ℝ) 1 := by
    rw [← htp]
    simpa [AffineMap.lineMap_apply_module] using ht
  have hnear : ∀ᶠ w in 𝓝 p, w.re ∈ Ioo (0 : ℝ) 1 :=
    continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hpre)
  apply hasRegularAnalyticArcAt_congr_nhds (hasRegularAnalyticArcAt_real_axis hpim)
  filter_upwards [hnear] with w hw
  rw [mem_complex_unit_segment_iff]
  exact ⟨fun h => ⟨h, hw.1.le, hw.2.le⟩, fun h => h.1⟩

/-- Every genuine straight segment is a regular analytic arc at every
point of its open segment. The actual normalization is complex affine. -/
theorem hasRegularAnalyticArcAt_complex_segment {a b p : ℂ}
    (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    FunctionTheory.HasRegularAnalyticArcAt (segment ℝ a b) p := by
  let q := fun w : ℂ => (w - a) / (b - a)
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  let A : ℂ →ᵃ[ℝ] ℂ := (b - a)⁻¹ • (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ a)
  have hA (w : ℂ) : A w = q w := by
    simp [A, q, div_eq_mul_inv, mul_comm]
  have hqa : q a = 0 := by simp [q]
  have hqb : q b = 1 := by simp [q, hd]
  have hclosed : q '' segment ℝ a b = segment ℝ (0 : ℂ) 1 := by
    simpa only [hA, hqa, hqb] using image_segment ℝ A a b
  have hopen : q '' openSegment ℝ a b = openSegment ℝ (0 : ℂ) 1 := by
    simpa only [hA, hqa, hqb] using image_openSegment ℝ A a b
  have hi : Injective q := by
    intro x y hxy
    exact sub_left_inj.mp ((div_left_inj' hd).mp hxy)
  have hpre : q ⁻¹' segment ℝ (0 : ℂ) 1 = segment ℝ a b := by
    rw [← hclosed, preimage_image_eq _ hi]
  have hqp : q p ∈ openSegment ℝ (0 : ℂ) 1 :=
    hopen ▸ mem_image_of_mem q hp
  have hq : AnalyticAt ℂ q p := (analyticAt_id.sub analyticAt_const).div_const
  have hdq : deriv q p ≠ 0 := by
    have hder : HasDerivAt q (1 / (b - a)) p := by
      simpa only [q, id_eq] using ((hasDerivAt_id p).sub_const a).div_const (b - a)
    rw [hder.deriv]
    exact div_ne_zero one_ne_zero hd
  simpa only [hpre] using hasRegularAnalyticArcAt_preimage_noncritical hq hdq
    (hasRegularAnalyticArcAt_complex_unit_segment hqp)

end MCWDClassification
