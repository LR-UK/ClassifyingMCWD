module
public import MCWDClassification.ClosedDiscAmbientNormalization

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A compact unit disc inside an open set can be enlarged slightly
while retaining its entire closed disc. This is the round-disc instance
of the tube-lemma argument already used for square neighbourhoods. -/
theorem exists_larger_closedBall_subset_open {W : Set ℂ}
    (hW : IsOpen W) (hKW : closedBall (0 : ℂ) 1 ⊆ W) :
    ∃ r : ℝ, 1 < r ∧ closedBall (0 : ℂ) r ⊆ W := by
  let n : Set (ℝ × ℂ) := (fun p : ℝ × ℂ => p.1 • p.2) ⁻¹' W
  have hn : IsOpen n := hW.preimage (continuous_fst.smul continuous_snd)
  have hprod : ({1} : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 ⊆ n := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht' : t = 1 := mem_singleton_iff.mp ht
    simpa [n, ht'] using hKW hx
  obtain ⟨A, B, hA, _, h1A, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hn hprod
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA 1 (h1A (mem_singleton 1))
  let r : ℝ := 1 + ε / 2
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr : 0 < r := lt_trans zero_lt_one hr1
  have hrA : r ∈ A := by
    apply hball
    change dist r 1 < ε
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]
    dsimp [r]
    linarith
  refine ⟨r, hr1, ?_⟩
  intro x hx
  have hy : r⁻¹ • x ∈ closedBall (0 : ℂ) 1 := by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx)
      (inv_nonneg.mpr hr.le)).trans (le_of_eq (inv_mul_cancel₀ hr.ne'))
  have hout := hAB (show (r, r⁻¹ • x) ∈ A ×ˢ B from ⟨hrA, hKB hy⟩)
  change r • (r⁻¹ • x) ∈ W at hout
  simpa only [smul_inv_smul₀ hr.ne'] using hout

/-- A round punctured collar is preconnected, as the continuous image of
an interval times the unit circle. -/
theorem isPreconnected_round_collar (r : ℝ) :
    IsPreconnected (ball (0 : ℂ) r \ closedBall (0 : ℂ) 1) := by
  let f : ℝ × Circle → ℂ := fun p => p.1 • (p.2 : ℂ)
  have hf : Continuous f := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have hpre : IsPreconnected ((Ioo 1 r) ×ˢ (univ : Set Circle)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have him : f '' ((Ioo 1 r) ×ˢ (univ : Set Circle)) =
      ball (0 : ℂ) r \ closedBall (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨⟨t, c⟩, ⟨ht, _⟩, rfl⟩
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hn : ‖t • (c : ℂ)‖ = t := by
        rw [norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos ht0, mul_one]
      change t • (c : ℂ) ∈ ball (0 : ℂ) r \ closedBall (0 : ℂ) 1
      constructor
      · apply mem_ball_zero_iff.mpr
        rw [hn]
        exact ht.2
      · intro h
        have H := mem_closedBall_zero_iff.mp h
        rw [hn] at H
        exact (not_le.mpr ht.1) H
    · rintro ⟨hzr, hz1⟩
      have hn1 : 1 < ‖z‖ := lt_of_not_ge (fun h => hz1 (mem_closedBall_zero_iff.mpr h))
      have hn0 : ‖z‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hn1)
      let c : Circle := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ hn0])⟩
      refine ⟨(‖z‖, c), ⟨⟨hn1, mem_ball_zero_iff.mp hzr⟩, mem_univ _⟩, ?_⟩
      change ‖z‖ • (‖z‖⁻¹ • z) = z
      exact smul_inv_smul₀ hn0 z
  rw [← him]
  exact hpre.image f hf.continuousOn

/-- Every stored closed topological disc has an arbitrarily small open
neighbourhood with preconnected punctured collar. No ambient regularity
is assumed of its boundary. -/
theorem IsClosedTopologicalDisc.exists_collar {A W : Set ℂ}
    (hA : IsClosedTopologicalDisc A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ N : Set ℂ, IsOpen N ∧ A ⊆ N ∧ N ⊆ W ∧ IsPreconnected (N \ A) := by
  obtain ⟨F, hF⟩ := hA.exists_ambient_normalization
  obtain ⟨r, hr, hsub⟩ := exists_larger_closedBall_subset_open (F.isOpenMap W hW)
    (by rw [← hF]; exact image_mono hAW)
  let N := F ⁻¹' ball (0 : ℂ) r
  have hpre : F ⁻¹' closedBall (0 : ℂ) 1 = A := by rw [← hF, F.preimage_image]
  refine ⟨N, isOpen_ball.preimage F.continuous, ?_, ?_, ?_⟩
  · intro z hz
    have hzF : F z ∈ closedBall (0 : ℂ) 1 := hF ▸ mem_image_of_mem F hz
    change F z ∈ ball (0 : ℂ) r
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hzF).trans_lt hr)
  · intro z hz
    obtain ⟨w, hw, heq⟩ := hsub (ball_subset_closedBall hz)
    exact F.injective heq ▸ hw
  · rw [← hpre]
    change IsPreconnected (F ⁻¹' ball (0 : ℂ) r \ F ⁻¹' closedBall (0 : ℂ) 1)
    rw [← preimage_sdiff]
    exact F.isPreconnected_preimage.mpr (isPreconnected_round_collar r)

end MCWDClassification
