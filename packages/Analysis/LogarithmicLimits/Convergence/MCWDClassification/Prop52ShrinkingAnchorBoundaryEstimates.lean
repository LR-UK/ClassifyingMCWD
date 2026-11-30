module
public import Mathlib.Analysis.Complex.Schwarz
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! Boundary estimates for the shrinking normalized anchors. All analytic
input is reused maximum modulus/removable dslope and univalent local degree. -/
@[expose] public section
open Set Filter Function Complex Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The holomorphic divided difference reads the actual map off its zero. -/
theorem prop52_zero_map_dslope_norm (f : ℂ → ℂ) (h0 : f 0 = 0) (z : ℂ) :
    ‖z‖*‖dslope f 0 z‖ = ‖f z‖ := by
  have h := congrArg norm (sub_smul_dslope_of_zero h0 z)
  simpa only [sub_zero,norm_smul] using h

/-- Small boundary values control the divided difference throughout the disc. -/
theorem prop52_zero_map_boundary_upper (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (h0 : f 0 = 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M)
    (a : ℂ) (ha : a ∈ closedBall 0 R) :
    ‖f a‖ ≤ (M/R)*‖a‖ := by
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) hR)).mpr hf
  have hds : ‖dslope f 0 a‖ ≤ M/R := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hd.diffContOnCl_ball subset_rfl) ?_ (by rwa [closure_ball 0 hR.ne'])
    intro z hz
    rw [frontier_ball 0 hR.ne'] at hz
    have hn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hs : ‖dslope f 0 z‖ = ‖f z‖/R := by
      apply (eq_div_iff hR.ne').mpr
      rw [mul_comm,←hn]
      exact prop52_zero_map_dslope_norm f h0 z
    rw [hs]
    exact div_le_div_of_nonneg_right (hbound z hz) hR.le
  rw [←prop52_zero_map_dslope_norm f h0 a,mul_comm]
  exact mul_le_mul_of_nonneg_right hds (norm_nonneg _)

/-- Large boundary values control the reciprocal divided difference of
an actual univalent map, including its removable value at the origin. -/
theorem prop52_zero_univalent_boundary_lower (f : ℂ → ℂ) (R M : ℝ)
    (hR : 0 < R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hi : InjOn f (closedBall 0 R)) (h0 : f 0 = 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) R, M ≤ ‖f z‖)
    (a : ℂ) (ha : a ∈ closedBall 0 R) :
    ‖a‖ ≤ (R/M)*‖f a‖ := by
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) hR)).mpr hf
  have hne (z : ℂ) (hz : z ∈ closedBall 0 R) : dslope f 0 z ≠ 0 := by
    by_cases hz0 : z = 0
    · rw [hz0,dslope_same]
      exact TauCeti.deriv_ne_zero_of_injOn (hf.mono ball_subset_closedBall) isOpen_ball
        (hi.mono ball_subset_closedBall) (mem_ball_self hR)
    · intro heq
      have hh := prop52_zero_map_dslope_norm f h0 z
      rw [heq,norm_zero,mul_zero] at hh
      exact hz0 (hi hz (mem_closedBall_self hR.le) ((norm_eq_zero.mp hh.symm).trans h0.symm))
  let q : ℂ → ℂ := fun z => (dslope f 0 z)⁻¹
  have hq : DifferentiableOn ℂ q (closedBall 0 R) := hd.inv hne
  have hqa : ‖q a‖ ≤ R/M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hq.diffContOnCl_ball subset_rfl) ?_ (by rwa [closure_ball 0 hR.ne'])
    intro z hz
    rw [frontier_ball 0 hR.ne'] at hz
    have hn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hs : ‖dslope f 0 z‖ = ‖f z‖/R := by
      apply (eq_div_iff hR.ne').mpr
      rw [mul_comm,←hn]
      exact prop52_zero_map_dslope_norm f h0 z
    change ‖(dslope f 0 z)⁻¹‖ ≤ _
    rw [norm_inv,hs,inv_div]
    exact div_le_div_of_nonneg_left hR.le hM (hbound z hz)
  have halg : ‖a‖ = ‖q a‖*‖f a‖ := by
    change ‖a‖ = ‖(dslope f 0 a)⁻¹‖*‖f a‖
    rw [norm_inv,←prop52_zero_map_dslope_norm f h0 a]
    field_simp [norm_ne_zero_iff.mpr (hne a ha)]
  rw [halg]
  exact mul_le_mul_of_nonneg_right hqa (norm_nonneg _)
end MCWDClassification
