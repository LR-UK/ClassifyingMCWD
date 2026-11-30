module
/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the dependency LICENSE.
The three proofs below expose local lemmas from
RiemannDynamics/Uniformization/HyperbolicSurface.lean
(exists_hyperbolicMetric_of_diffeomorph). The dependency is not modified.
-/
public import RiemannDynamics.Uniformization.HyperbolicSurface

@[expose] public section
open Metric Set Topology Filter RiemannDynamics
noncomputable section
namespace MCWDClassification

theorem disc_distance_continuousOn : ∀ c : ℂ, c ∈ ball (0 : ℂ) 1 →
    ContinuousOn (fun z : ℂ => hyperbolicDistDisk c z) (ball (0 : ℂ) 1) := by
  intro c hc
  have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
  have hnum : Continuous fun z : ℂ => ‖c - z‖ := (continuous_const.sub continuous_id).norm
  have hden : Continuous fun z : ℂ => Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
    Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))
  have hdiv : ContinuousOn
      (fun z : ℂ => ‖c - z‖ / Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2))) (ball (0 : ℂ) 1) := by
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne'
  change ContinuousOn (fun z : ℂ =>
    2 * Real.arsinh (‖c - z‖ / Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)))) (ball (0 : ℂ) 1)
  exact continuousOn_const.mul (Real.continuous_arsinh.comp_continuousOn hdiv)

private theorem disc_sublevel_radius_bound : ∀ a S : ℝ, 0 ≤ a → a < 1 → 0 ≤ S →
    1 - (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) < 1 ∧
    ∀ u : ℝ, 0 ≤ u → u < 1 → (a < u → (u - a) ^ 2 ≤ 2 * S ^ 2 * (1 - u)) →
      u ≤ 1 - (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) := by
  intro a S ha0 ha1 hS0
  have hK1 : (1 : ℝ) ≤ 2 * S ^ 2 + 1 := by nlinarith [sq_nonneg S]
  have hden : (0 : ℝ) < 4 * (2 * S ^ 2 + 1) := by linarith
  have hfrac_pos : 0 < (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) := by
    have h1 : 0 < (1 - a) ^ 2 := pow_pos (by linarith) 2
    positivity
  have hfrac_le : (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) ≤ (1 - a) / 4 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    have h1 : (1 - a) ^ 2 ≤ 1 - a := by nlinarith
    nlinarith
  refine ⟨by linarith, ?_⟩
  intro u hu0 hu1 himp
  rcases le_or_gt u a with hua | hua
  · linarith
  · have h5 := himp hua
    by_contra hcon
    push Not at hcon
    have h7 : 1 - u < (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) := by linarith
    have h9 : 2 * S ^ 2 * (1 - u) ≤
        2 * S ^ 2 * ((1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left h7.le (by positivity)
    have h10 : 2 * S ^ 2 * ((1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1))) +
        (1 - a) ^ 2 / (4 * (2 * S ^ 2 + 1)) = (1 - a) ^ 2 / 4 := by
      field_simp
    have h8 : (u - a) ^ 2 < (1 - a) ^ 2 / 4 := by linarith
    have h12 : u - a < (1 - a) / 2 := by
      by_contra h12c
      push Not at h12c
      nlinarith [h8]
    linarith

theorem disc_distance_sublevel_isCompact : ∀ c : ℂ, c ∈ ball (0 : ℂ) 1 → ∀ R : ℝ,
    IsCompact {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ hyperbolicDistDisk c z ≤ R} := by
  intro c hc R
  rcases le_or_gt 0 R with hR | hR
  · have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
    have hS0 : 0 ≤ Real.sinh (R / 2) := by
      rw [← Real.sinh_zero]
      exact Real.sinh_le_sinh.mpr (by linarith)
    obtain ⟨hrr1, hrrB⟩ := disc_sublevel_radius_bound ‖c‖ (Real.sinh (R / 2)) (norm_nonneg c) hc1 hS0
    have hsubset : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ hyperbolicDistDisk c z ≤ R} ⊆
        closedBall (0 : ℂ)
          (1 - (1 - ‖c‖) ^ 2 / (4 * (2 * Real.sinh (R / 2) ^ 2 + 1))) := by
      rintro z ⟨hz, hρz⟩
      rw [mem_closedBall_zero_iff]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine hrrB ‖z‖ (norm_nonneg z) hz1 ?_
      intro hzc
      have hfc : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
      have hfz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hP_pos : 0 < (1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_pos hfc hfz
      have hsq_pos : 0 < Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) := Real.sqrt_pos.mpr hP_pos
      have hρz' : 2 * Real.arsinh (‖c - z‖ / Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2))) ≤ R :=
        hρz
      have ht : ‖c - z‖ / Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) ≤ Real.sinh (R / 2) := by
        have h3 : Real.arsinh (‖c - z‖ / Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2))) ≤
            Real.arsinh (Real.sinh (R / 2)) := by
          rw [Real.arsinh_sinh]
          linarith
        exact Real.arsinh_le_arsinh.mp h3
      have hnum : ‖c - z‖ ≤ Real.sinh (R / 2) * Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by
        rw [div_le_iff₀ hsq_pos] at ht
        linarith
      have hcz2 : ‖c - z‖ ^ 2 ≤ Real.sinh (R / 2) ^ 2 * ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by
        have hsqnn := Real.sqrt_nonneg ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2))
        have h4 : ‖c - z‖ ^ 2 ≤
            (Real.sinh (R / 2) * Real.sqrt ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2))) ^ 2 := by
          nlinarith [norm_nonneg (c - z)]
        rwa [mul_pow, Real.sq_sqrt hP_pos.le] at h4
      have hzc' : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
      have hrev : ‖z - c‖ = ‖c - z‖ := norm_sub_rev z c
      have h6 : (‖z‖ - ‖c‖) ^ 2 ≤ ‖c - z‖ ^ 2 := by
        nlinarith [norm_nonneg (c - z)]
      have hA : (1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖c‖, hfz.le]
      have hB : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by
        nlinarith [norm_nonneg z]
      calc (‖z‖ - ‖c‖) ^ 2 ≤ ‖c - z‖ ^ 2 := h6
        _ ≤ Real.sinh (R / 2) ^ 2 * ((1 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2)) := hcz2
        _ ≤ Real.sinh (R / 2) ^ 2 * (2 * (1 - ‖z‖)) :=
            mul_le_mul_of_nonneg_left (hA.trans hB) (sq_nonneg _)
        _ = 2 * Real.sinh (R / 2) ^ 2 * (1 - ‖z‖) := by ring
    have hA_eq : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ hyperbolicDistDisk c z ≤ R} =
        closedBall (0 : ℂ) (1 - (1 - ‖c‖) ^ 2 / (4 * (2 * Real.sinh (R / 2) ^ 2 + 1))) ∩
          (fun z : ℂ => hyperbolicDistDisk c z) ⁻¹' Set.Iic R := by
      ext z
      constructor
      · rintro ⟨hz, hρz⟩
        exact ⟨hsubset ⟨hz, hρz⟩, hρz⟩
      · rintro ⟨hz, hρz⟩
        exact ⟨closedBall_subset_ball hrr1 hz, hρz⟩
    rw [hA_eq]
    have hclosed : IsClosed
        (closedBall (0 : ℂ) (1 - (1 - ‖c‖) ^ 2 / (4 * (2 * Real.sinh (R / 2) ^ 2 + 1))) ∩
          (fun z : ℂ => hyperbolicDistDisk c z) ⁻¹' Set.Iic R) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        ((disc_distance_continuousOn c hc).mono (closedBall_subset_ball hrr1)) isClosed_closedBall isClosed_Iic
    exact (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hclosed Set.inter_subset_left
  · have hempty : {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ hyperbolicDistDisk c z ≤ R} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      have := hyperbolicDistDisk_nonneg c z
      intro hle
      linarith
    rw [hempty]
    exact isCompact_empty

end MCWDClassification
