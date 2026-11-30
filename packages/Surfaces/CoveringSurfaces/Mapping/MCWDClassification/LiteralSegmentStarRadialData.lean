module
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Connected
@[expose] public section
noncomputable section
open Set Metric Function
namespace MCWDClassification

/-- The actual affine parametrizations of finitely many nondegenerate
segments can be truncated at a common radius. All radial monotonicity,
endpoint-radius and exact truncated-image data are PROVED by elementary
norm identities; no common-radius/star certificate is an input. -/
theorem literal_segment_star_radial_data
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (p : E) (q : ι → E) (hq : ∀ i,p ≠ q i)
    {r : ℝ} (hr : 0 < r) (hrq : ∀ i,r ≤ ‖q i-p‖) :
    let γ := fun i (t : ℝ) => p+t • (q i-p)
    let s := fun i => r/‖q i-p‖
    (∀ i,0 < s i) ∧ (∀ i,ContinuousOn (γ i) (Icc 0 (s i))) ∧
      (∀ i,γ i 0 = p) ∧
      (∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i))) ∧
      (∀ i,‖γ i (s i)-p‖ = r) ∧
      ∀ i,γ i '' Icc 0 (s i) = segment ℝ p (q i) ∩ closedBall p r := by
  let γ := fun i (t : ℝ) => p+t • (q i-p)
  let s := fun i => r/‖q i-p‖
  have hnorm (i : ι) : 0 < ‖q i-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq i).symm)
  have hs (i : ι) : 0 < s i := div_pos hr (hnorm i)
  have hs1 (i : ι) : s i ≤ 1 := (div_le_one (hnorm i)).mpr (hrq i)
  have hn (i : ι) (t : ℝ) (ht : 0 ≤ t) : ‖γ i t-p‖ = t*‖q i-p‖ := by
    simp only [γ,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  · intro i
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  · intro i
    simp only [zero_smul,add_zero]
  · intro i a ha b hb hab
    change ‖γ i a-p‖ < ‖γ i b-p‖
    rw [hn i a ha.1,hn i b hb.1]
    exact mul_lt_mul_of_pos_right hab (hnorm i)
  · intro i
    rw [hn i (s i) (hs i).le]
    exact div_mul_cancel₀ r (ne_of_gt (hnorm i))
  · intro i
    rw [segment_eq_image' ℝ p (q i)]
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨⟨t,⟨ht.1,ht.2.trans (hs1 i)⟩,rfl⟩,?_⟩
      change dist (γ i t) p ≤ r
      rw [dist_eq_norm,hn i t ht.1]
      exact (le_div_iff₀ (hnorm i)).mp ht.2
    · rintro ⟨⟨t,ht,htz⟩,hzb⟩
      have hnormz : ‖γ i t-p‖ ≤ r := by
        change dist z p ≤ r at hzb
        simpa only [γ,htz,dist_eq_norm] using hzb
      refine ⟨t,⟨ht.1,?_⟩,htz⟩
      apply (le_div_iff₀ (hnorm i)).mpr
      rwa [hn i t ht.1] at hnormz

end MCWDClassification

