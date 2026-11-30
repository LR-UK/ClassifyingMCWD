module
public import MCWDClassification.Prop52ShrinkingAnchorBoundaryEstimates
public import MCWDClassification.Prop52DiscUnivalentSphericalSelection

@[expose] public section
open Set Filter Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A finite constant boundary limit of zero-fixed holomorphic maps is zero. -/
theorem prop52_constant_circle_limit_eq_zero
    (f : ℕ → ℂ → ℂ) (R : ℝ) (hR : 0 < R) (b : ℂ)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (closedBall 0 R))
    (h0 : ∀ᶠ n in atTop, f n 0 = 0)
    (hc : TendstoUniformlyOn f (fun _ => b) atTop (sphere (0 : ℂ) R)) : b = 0 := by
  by_contra hb
  have hpos : 0 < ‖b‖/2 := half_pos (norm_pos_iff.mpr hb)
  obtain ⟨n,hn,hn0,hu⟩ := (hf.and (h0.and ((Metric.tendstoUniformlyOn_iff.mp hc) (‖b‖/2) hpos))).exists
  have hmax : ‖f n 0-b‖ ≤ ‖b‖/2 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ((hn.sub_const b).diffContOnCl_ball subset_rfl) ?_ (subset_closure (mem_ball_self hR))
    intro z hz
    rw [frontier_ball 0 hR.ne'] at hz
    simpa only [dist_eq_norm,norm_sub_rev] using (hu z hz).le
  rw [hn0,zero_sub,norm_neg] at hmax
  linarith [norm_pos_iff.mpr hb]

/-- The actual upper anchor comparison excludes convergence to zero. -/
theorem prop52_zero_circle_limit_forbidden_by_upper_anchor
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (closedBall 0 R))
    (h0 : ∀ᶠ n in atTop, f n 0 = 0)
    (ha : ∀ᶠ n in atTop, 0 < t n ∧ a n ∈ closedBall 0 R ∧ ‖a n‖ ≤ B*t n ∧ ‖f n (a n)‖ = t n)
    (hc : TendstoUniformlyOn f (fun _ => (0 : ℂ)) atTop (sphere (0 : ℂ) R)) : False := by
  let M := R/(2*B)
  have hM : 0 < M := div_pos hR (mul_pos (by norm_num) hB)
  obtain ⟨n,hn,hn0,ha,hu⟩ := (hf.and (h0.and (ha.and ((Metric.tendstoUniformlyOn_iff.mp hc) M hM)))).exists
  have hb : ∀ z ∈ sphere (0 : ℂ) R, ‖f n z‖ ≤ M := by
    intro z hz
    simpa only [dist_zero_left] using (hu z hz).le
  have hh := prop52_zero_map_boundary_upper (f n) R M hR hn hn0 hb (a n) ha.2.1
  rw [ha.2.2.2] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left ha.2.2.1 (div_nonneg hM.le hR.le))
  have hcoef : M/R*B = (1 : ℝ)/2 := by dsimp only [M]; field_simp
  rw [←mul_assoc,hcoef] at hh'
  linarith [ha.1]

/-- The actual lower anchor comparison excludes reciprocal convergence to
zero, and hence an infinite spherical limit. No inverse-map existence is used. -/
theorem prop52_reciprocal_circle_limit_forbidden_by_lower_anchor
    (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (t : ℕ → ℝ)
    (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (closedBall 0 R))
    (hi : ∀ᶠ n in atTop, InjOn (f n) (closedBall 0 R))
    (h0 : ∀ᶠ n in atTop, f n 0 = 0)
    (ha : ∀ᶠ n in atTop, 0 < t n ∧ a n ∈ closedBall 0 R ∧ A*t n ≤ ‖a n‖ ∧ ‖f n (a n)‖ = t n)
    (hc : TendstoUniformlyOn (fun n z => (f n z)⁻¹) (fun _ => (0 : ℂ)) atTop
      (sphere (0 : ℂ) R)) : False := by
  let M := 2*R/A
  have hM : 0 < M := div_pos (mul_pos (by norm_num) hR) hA
  obtain ⟨n,hn,hni,hn0,ha,hu⟩ :=
    (hf.and (hi.and (h0.and (ha.and ((Metric.tendstoUniformlyOn_iff.mp hc) (1/M) (one_div_pos.mpr hM)))))).exists
  have hb : ∀ z ∈ sphere (0 : ℂ) R, M ≤ ‖f n z‖ := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro heq
      have hh := mem_sphere_zero_iff_norm.mp hz
      rw [heq,norm_zero] at hh
      exact hR.ne' hh.symm
    have hfz : f n z ≠ 0 := by
      intro heq
      exact hz0 (hni (sphere_subset_closedBall hz) (mem_closedBall_self hR.le) (heq.trans hn0.symm))
    have hh : ‖f n z‖⁻¹ ≤ 1/M := by
      simpa only [dist_zero_left,norm_inv] using (hu z hz).le
    exact (inv_le_inv₀ (norm_pos_iff.mpr hfz) hM).mp (by simpa only [one_div] using hh)
  have hh := prop52_zero_univalent_boundary_lower (f n) R M hR hM hn hni hn0 hb (a n) ha.2.1
  rw [ha.2.2.2] at hh
  have hh' := ha.2.2.1.trans hh
  have hcoef : R/M = A/2 := by dsimp only [M]; field_simp
  rw [hcoef] at hh'
  nlinarith [ha.1]
end MCWDClassification

