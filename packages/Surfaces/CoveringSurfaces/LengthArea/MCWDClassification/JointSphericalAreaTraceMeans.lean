module
public import MCWDClassification.SphericalTraceSetLimits
public import MCWDClassification.AhlforsMultiplicityLayerMean
public import MCWDClassification.AhlforsAffineTraceUnion
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal
namespace MCWDClassification
/-- Two ACTUAL positive normalization denominators and complementary
masses: a simultaneous selected-side bound yields a mean discrepancy.
Both complement masses remain explicit; no normalized mean inequality is assumed. -/
theorem normalized_joint_side_fraction_bound
    {A T a a' t t' k l L : ℝ}
    (hA : 0 < A) (hT : 0 < T)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hadd : a+a' = A) (htadd : t+t' = T)
    (hside : (a ≤ k*L ∧ t ≤ l*L) ∨ (a' ≤ k*L ∧ t' ≤ l*L)) :
    |a/A-t/T| ≤ (k/A+l/T)*L := by
  have hsmall {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hb : x ≤ k*L ∧ y ≤ l*L) : |x/A-y/T| ≤ (k/A+l/T)*L := by
    have hx0 := div_nonneg hx hA.le
    have hy0 := div_nonneg hy hT.le
    have hxB := div_le_div_of_nonneg_right hb.1 hA.le
    have hyB := div_le_div_of_nonneg_right hb.2 hT.le
    have hxy : |x/A-y/T| ≤ x/A+y/T := abs_le.mpr ⟨by linarith,by linarith⟩
    calc
      _ ≤ x/A+y/T := hxy
      _ ≤ (k*L)/A+(l*L)/T := add_le_add hxB hyB
      _ = _ := by ring
  rcases hside with hs | hs
  · exact hsmall ha ht hs
  · have hh := hsmall ha' ht' hs
    have hAA : a/A+a'/A = 1 := by rw [←add_div,hadd,div_self hA.ne']
    have hTT : t/T+t'/T = 1 := by rw [←add_div,htadd,div_self hT.ne']
    have heq : a'/A-t'/T = -(a/A-t/T) := by linarith
    simpa only [heq,abs_neg] using hh

/-- Exact complementary weighted masses before taking toReal. Finiteness
of BOTH parts is derived from the original whole integral. -/
theorem weighted_setIntegral_real_partition
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ≥0∞)
    {U W : Set X} (hW : MeasurableSet W) (hWU : W ⊆ U)
    (hfin : (∫⁻ x in U,g x ∂μ) ≠ ∞) :
    (∫⁻ x in W,g x ∂μ).toReal + (∫⁻ x in U \ W,g x ∂μ).toReal =
      (∫⁻ x in U,g x ∂μ).toReal := by
  have hWfin : (∫⁻ x in W,g x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set hWU)
  have hCfin : (∫⁻ x in U \ W,g x ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set sdiff_subset)
  have hh := lintegral_inter_add_sdiff (μ := μ) g U hW
  rw [inter_eq_right.mpr hWU] at hh
  rw [←ENNReal.toReal_add hWfin hCfin,hh]

/-- The ORIGINAL affine trace has the exact complementary partition
identity, on the original restricted parameter measure, even along slits. -/
theorem affineSphericalTrace_real_partition
    {U W : Set ℂ} (hU : MeasurableSet U) (hW : MeasurableSet W) (hWU : W ⊆ U)
    (x v : ℂ) (J : Set ℝ) (hfin : affineSphericalTrace x v J U ≠ ∞) :
    (affineSphericalTrace x v J W).toReal +
      (affineSphericalTrace x v J (U \ W)).toReal =
      (affineSphericalTrace x v J U).toReal := by
  have hm : Measurable (fun t : ℝ => x+t • v) := by fun_prop
  have heq : (fun t : ℝ => x+t • v) ⁻¹' (U \ W) =
      ((fun t : ℝ => x+t • v) ⁻¹' U) \ ((fun t : ℝ => x+t • v) ⁻¹' W) := rfl
  rw [affineSphericalTrace_eq_parameter_setIntegral x v J hW,
    affineSphericalTrace_eq_parameter_setIntegral x v J (hU.diff hW),
    affineSphericalTrace_eq_parameter_setIntegral x v J hU,heq]
  apply weighted_setIntegral_real_partition (volume.restrict J) _ (hW.preimage hm) (preimage_mono hWU)
  rwa [←affineSphericalTrace_eq_parameter_setIntegral x v J hU]
end MCWDClassification
