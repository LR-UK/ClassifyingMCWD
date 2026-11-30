module
public import MCWDClassification.RetainedEdgeOriginalStarLabel
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Reversing the original edge parameter changes d and t, but preserves
both the SAME chart and the SAME signed bank offset h. -/
@[simp] theorem inverseAxisOffsetCoord_neg_neg_param (d h t : ℝ) :
    inverseAxisOffsetCoord (-d) h (-t) = inverseAxisOffsetCoord d h t := by
  simp only [inverseAxisOffsetCoord,neg_mul_neg]

@[simp] theorem inverseAxisBank_neg_neg_param
    (e : OpenPartialHomeomorph ℂ ℂ) (d h t : ℝ) :
    inverseAxisBank e (-d) h (-t) = inverseAxisBank e d h t := by
  simp only [inverseAxisBank,inverseAxisOffsetCoord_neg_neg_param]

/-- Exact carrier identity for a terminal prefix, retaining original
physical banks and their signed offset. -/
theorem inverse_axis_reversed_interval_image
    (e : OpenPartialHomeomorph ℂ ℂ) (d h a b : ℝ) :
    inverseAxisBank e (-d) h '' Icc (-b) (-a) = inverseAxisBank e d h '' Icc a b := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
    have hh := inverseAxisBank_neg_neg_param e d h (-t)
    simpa only [neg_neg] using hh.symm
  · rintro ⟨t,ht,rfl⟩
    exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      inverseAxisBank_neg_neg_param e d h t⟩

/-- The SAME retained edge's TERMINAL half-prefix also acquires a unique
original-star label. The proof uses exact parameter reversal, never a new
chart or an unproved half-branch matching assumption. -/
theorem retained_axis_edge_terminal_unique_original_star_label
    {ι : Type*} [Fintype ι] (S : Set ℂ) (γ : ι → ℝ → ℂ) (p : ℂ)
    (s : ι → ℝ) (hs : ∀ i,0 < s i)
    (hγc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hγ0 : ∀ i,γ i 0 = p)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    {r : ℝ} (hr : 0 < r) (hcover : S ∩ closedBall p r = ⋃ i,γ i '' Icc 0 (s i))
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target)
    (hphysical : inverseAxisBank e d 0 '' Icc a b ⊆ S)
    (hcenter : inverseAxisBank e d 0 b = p) :
    ∃ c : ℝ,a < c ∧ c < b ∧ inverseAxisBank e d 0 '' Icc c b ⊆ ball p r ∧
      ∃! i : ι,inverseAxisBank e d 0 '' Icc c b ⊆ γ i '' Icc 0 (s i) := by
  have ht : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t htt
    have hh := htarget (-t) ⟨by linarith [htt.2],by linarith [htt.1]⟩
    simpa only [← inverseAxisOffsetCoord_neg_neg_param d 0 (-t),neg_neg] using hh
  have hp : inverseAxisBank e (-d) 0 '' Icc (-b) (-a) ⊆ S := by
    rw [inverse_axis_reversed_interval_image]
    exact hphysical
  have hz : inverseAxisBank e (-d) 0 (-b) = p := by
    simpa only [inverseAxisBank_neg_neg_param] using hcenter
  obtain ⟨c,hbc,hca,hball,hlabel⟩ := retained_axis_edge_unique_original_star_label
    S γ p s hs hγc hγ0 hpair hr hcover e hei (neg_ne_zero.mpr hd)
      (neg_lt_neg hab) ht hp hz
  have heq : inverseAxisBank e (-d) 0 '' Icc (-b) c =
      inverseAxisBank e d 0 '' Icc (-c) b := by
    simpa only [neg_neg] using inverse_axis_reversed_interval_image e d 0 (-c) b
  refine ⟨-c,by linarith,by linarith,?_,?_⟩
  · rwa [← heq]
  · rwa [← heq]
end MCWDClassification
