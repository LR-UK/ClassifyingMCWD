module
public import MCWDClassification.SphericalTraceSetLimits
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- A genuine nondegenerate affine test segment wholly in U has uniformly
POSITIVE ORIGINAL spherical parameter-trace under bounded parallel shifts.
The lower bound is DERIVED from the explicit factor-two sphere speed. -/
theorem affine_interior_test_segment_uniform_trace_pos
    {U : Set ℂ} (z d n : ℂ) (hd : d ≠ 0) {r : ℝ} (hr : 0 < r)
    (hinside : ∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • n+s • d ∈ U) :
    ∃ c : ℝ,0 < c ∧ ∀ t ∈ Ioo (0 : ℝ) r,
      ENNReal.ofReal c ≤ affineSphericalTrace (z+t • n) d (Icc (-r) r) U := by
  let M := ‖z‖+r*‖n‖+r*‖d‖
  have hM : 0 ≤ M := by dsimp [M];positivity
  let c₀ := 2*‖d‖/(1+M^2)
  have hc₀ : 0 < c₀ := by dsimp [c₀];exact div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hd)) (by positivity)
  refine ⟨c₀*(2*r),mul_pos hc₀ (by positivity),?_⟩
  intro t ht
  have hnorm (s : ℝ) (hs : s ∈ Icc (-r) r) : ‖z+t • n+s • d‖ ≤ M := by
    have hsabs : |s| ≤ r := abs_le.mpr hs
    have htabs : |t| ≤ r := by rw [abs_of_pos ht.1];exact ht.2.le
    calc
      _ ≤ ‖z+t • n‖+‖s • d‖ := norm_add_le _ _
      _ ≤ (‖z‖+‖t • n‖)+‖s • d‖ := add_le_add (norm_add_le z (t • n)) le_rfl
      _ = ‖z‖+|t| *‖n‖+|s| *‖d‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ M := by dsimp [M];gcongr
  have hset : Icc (-r) r ∩ {s : ℝ | z+t • n+s • d ∈ U} = Icc (-r) r :=
    inter_eq_left.mpr (fun s hs => hinside t ht s hs)
  unfold affineSphericalTrace
  rw [hset]
  calc
    ENNReal.ofReal (c₀*(2*r)) = ∫⁻ _s in Icc (-r) r,ENNReal.ofReal c₀ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,←ENNReal.ofReal_mul hc₀.le]
      congr 1
      ring
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hc : HasDerivAt (fun u : ℝ => z+t • n+u • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add (z+t • n)
      rw [←ofReal_norm,norm_deriv_stereoEmbed_coe_curve hc.differentiableAt,hc.deriv]
      apply ENNReal.ofReal_le_ofReal
      have hden : 1+‖z+t • n+s • d‖^2 ≤ 1+M^2 := by
        have hh := hnorm s hs
        nlinarith [norm_nonneg (z+t • n+s • d)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- The displacement of every point of the SAME affine parameter interval
is exactly the same; hence the original test segment is the uniform limit. -/
theorem affine_test_shift_distance (z d n : ℂ) (s t : ℝ) :
    dist (z+t • n+s • d) (z+s • d) = |t| *‖n‖ := by
  rw [dist_eq_norm,show (z+t • n+s • d)-(z+s • d) = t • n by abel,norm_smul,Real.norm_eq_abs]
end MCWDClassification
