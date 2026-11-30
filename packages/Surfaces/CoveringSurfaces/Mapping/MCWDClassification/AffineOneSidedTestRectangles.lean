module
public import MCWDClassification.PolygonalCutAffineTestGerms
public import MCWDClassification.OccupiedMetricGermCharts
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- An explicit affine axis and its genuine occupied side give ONE actual
closed affine subsegment and ordinary one-sided parallel interior shifts.
All carriers/parameters are kept affine in the ORIGINAL complex plane. -/
theorem explicit_affine_axis_one_sided_test_rectangle
    {A U V : Set ℂ} {z d : ℂ} (hd : d ≠ 0) (e : ℂ ≃ₜ ℂ)
    (he : ∀ w,e w = (w-z)/d) (hV : IsOpen V) (hzV : z ∈ V)
    (haxis : ∀ w ∈ V,w ∈ A ↔ (e w).im = 0)
    (hside : (∀ w ∈ V,w ∈ U ↔ (e w).im < 0) ∨
      (∀ w ∈ V,w ∈ U ↔ 0 < (e w).im)) :
    ∃ r : ℝ,0 < r ∧ ∃ n : ℂ,(n = Complex.I*d ∨ n = -(Complex.I*d)) ∧ n ≠ 0 ∧
      (∀ s ∈ Icc (-r) r,z+s • d ∈ A ∩ V) ∧
      (∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • n+s • d ∈ U ∩ V) := by
  obtain ⟨R,hR,hRV⟩ := Metric.isOpen_iff.mp hV z hzV
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let r : ℝ := R/(4*‖d‖)
  have hr : 0 < r := by dsimp [r];positivity
  have hrnorm : r*‖d‖ = R/4 := by dsimp [r];field_simp
  have hwindow (n : ℂ) (hn : ‖n‖ = ‖d‖) (s t : ℝ)
      (hs : s ∈ Icc (-r) r) (ht : t ∈ Icc (0 : ℝ) r) : z+t • n+s • d ∈ V := by
    apply hRV
    rw [mem_ball,dist_eq_norm,show (z+t • n+s • d)-z = t • n+s • d by abel]
    have hsabs : |s| ≤ r := abs_le.mpr hs
    have htabs : |t| ≤ r := by rw [abs_of_nonneg ht.1];exact ht.2
    calc
      ‖t • n+s • d‖ ≤ ‖t • n‖+‖s • d‖ := norm_add_le _ _
      _ = |t| *‖d‖+|s| *‖d‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hn]
      _ ≤ r*‖d‖+r*‖d‖ := add_le_add
        (mul_le_mul_of_nonneg_right htabs (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _))
      _ < R := by rw [hrnorm];linarith
  have hplus (s t : ℝ) : (e (z+t • (Complex.I*d)+s • d)).im = t := by
    rw [he]
    have hh : (z+t • (Complex.I*d)+s • d-z)/d = (s : ℂ)+(t : ℂ)*Complex.I := by
      simp only [Complex.real_smul]
      field_simp
      ring
    rw [hh]
    simp
  have hminus (s t : ℝ) : (e (z+t • (-(Complex.I*d))+s • d)).im = -t := by
    rw [he]
    have hh : (z+t • (-(Complex.I*d))+s • d-z)/d = (s : ℂ)-(t : ℂ)*Complex.I := by
      simp only [Complex.real_smul]
      field_simp
      ring
    rw [hh]
    simp
  have hbase (s : ℝ) (hs : s ∈ Icc (-r) r) : z+s • d ∈ A ∩ V := by
    have hpoint := hwindow (Complex.I*d) (by simp) s 0 hs ⟨le_rfl,hr.le⟩
    simp only [zero_smul,add_zero] at hpoint
    refine ⟨(haxis _ hpoint).mpr ?_,hpoint⟩
    have hh := hplus s 0
    simpa only [zero_smul,add_zero] using hh
  rcases hside with hneg | hpos
  · refine ⟨r,hr,-(Complex.I*d),Or.inr rfl,neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hd),hbase,?_⟩
    intro t ht s hs
    have hp := hwindow (-(Complex.I*d)) (by simp) s t hs ⟨ht.1.le,ht.2.le⟩
    exact ⟨(hneg _ hp).mpr (by rw [hminus];linarith [ht.1]),hp⟩
  · refine ⟨r,hr,Complex.I*d,Or.inl rfl,mul_ne_zero Complex.I_ne_zero hd,hbase,?_⟩
    intro t ht s hs
    have hp := hwindow (Complex.I*d) (by simp) s t hs ⟨ht.1.le,ht.2.le⟩
    exact ⟨(hpos _ hp).mpr (by rw [hplus];exact ht.1),hp⟩
end MCWDClassification
