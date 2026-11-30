module
public import MCWDClassification.AnnulusExponentialModel
public import MCWDClassification.PuncturedAnnulusRigidity

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- The positive ratio of logarithmic radii of a holomorphic annulus
coordinate is a positive integer. -/
theorem annulus_log_radius_ratio_positive_integer
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source) :
    ∃ n : ℤ, 0 < n ∧ Real.log s / Real.log r = (n : ℝ) := by
  let R := Real.log s / Real.log r
  have hR : 0 < R := div_pos_of_neg_of_neg (Real.log_neg hs0 hs1) (Real.log_neg hr hr1)
  have hne : ∀ z ∈ e.source, e z ≠ 0 := by
    intro z hz
    have h := e.map_source hz
    rw [ht] at h
    exact norm_pos_iff.mp (hs0.trans h.1)
  have hint (A B : ℝ)
      (hlog : ∀ z ∈ e.source, Real.log ‖e z‖ = A * Real.log ‖z‖ + B) :
      ∃ n : ℤ, A = (n : ℝ) := by
    obtain ⟨c, hc, hm⟩ := annulus_coordinate_exponential_model e r A B hr hr1 hs he hne hlog
    exact exponential_model_coefficient_integer e (Real.log r) 0 A
      (Real.log_neg hr hr1) c hc hm
  rcases annulus_coordinate_log_norm_alternatives e r s hr hr1 hs0 hs1 hs ht he with h | h
  · obtain ⟨n, hn⟩ := hint R 0 (by simpa only [add_zero] using h)
    have hnpos : (0 : ℝ) < (n : ℝ) := hn ▸ hR
    exact ⟨n, by exact_mod_cast hnpos, hn⟩
  · obtain ⟨n, hn⟩ := hint (-R) (Real.log s) (by
      intro z hz
      rw [h z hz]
      dsimp [R]
      ring)
    have hv : R = ((-n : ℤ) : ℝ) := by
      rw [Int.cast_neg]
      linarith
    have hnpos : (0 : ℝ) < ((-n : ℤ) : ℝ) := hv ▸ hR
    exact ⟨-n, by exact_mod_cast hnpos, hv⟩

/-- In particular the positive logarithmic radius ratio is at least one. -/
theorem one_le_annulus_log_radius_ratio
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source) :
    1 ≤ Real.log s / Real.log r := by
  obtain ⟨n, hn, hval⟩ := annulus_log_radius_ratio_positive_integer
    e r s hr hr1 hs0 hs1 hs ht he
  rw [hval]
  exact_mod_cast (show (1 : ℤ) ≤ n by omega)

/-- Biholomorphic round annuli with positive inner radii have the same radius. -/
theorem biholomorphic_round_annulus_radii_eq
    (e : OpenPartialHomeomorph ℂ ℂ) (r s : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source)
    (hei : DifferentiableOn ℂ e.symm e.target) : r = s := by
  have hf := one_le_annulus_log_radius_ratio e r s hr hr1 hs0 hs1 hs ht he
  have hi := one_le_annulus_log_radius_ratio e.symm s r hs0 hs1 hr hr1 ht hs hei
  have hsr : Real.log s ≤ Real.log r := by
    simpa only [one_mul] using (le_div_iff_of_neg (Real.log_neg hr hr1)).mp hf
  have hrs : Real.log r ≤ Real.log s := by
    simpa only [one_mul] using (le_div_iff_of_neg (Real.log_neg hs0 hs1)).mp hi
  have h := congrArg Real.exp (le_antisymm hrs hsr)
  simpa only [Real.exp_log hr, Real.exp_log hs0] using h

/-- The inner radius of any conformal round-annulus model of a surface is
unique, including the punctured-disc radius zero. -/
theorem conformal_round_annulus_model_radius_unique
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (r s : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hr : HasConformalRoundAnnulusModel M r)
    (hs : HasConformalRoundAnnulusModel M s) : r = s := by
  by_cases hzero : r = 0
  · subst r
    exact (conformal_round_model_radius_zero_of_puncturedDisc hr s hs0 hs).symm
  by_cases hzero' : s = 0
  · subst s
    exact conformal_round_model_radius_zero_of_puncturedDisc hs r hr0 hr
  obtain ⟨e, hes, het, he, hei⟩ := compare_conformal_round_annulus_models r s hr hs
  exact biholomorphic_round_annulus_radii_eq e r s
    (lt_of_le_of_ne hr0 (Ne.symm hzero)) hr1
    (lt_of_le_of_ne hs0 (Ne.symm hzero')) hs1 hes het he hei

end MCWDClassification
