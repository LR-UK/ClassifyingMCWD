module
public import FunctionTheory.Analytic.FiniteInterpolation
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Field.Lemmas
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Polynomial Bornology Metric Complex
open scoped Topology
namespace MCWDClassification
/-- Liouville with an actual norm bound only outside a compact set.
The compact image supplies the missing interior bound; no global bound
or finite-limit premise is inserted. -/
theorem entire_eq_const_of_eventually_norm_bounded
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (C : ℝ)
    (hb : ∀ᶠ z in cobounded ℂ,‖f z‖ ≤ C) :
    f = Function.const ℂ (f 0) := by
  have hs : {z : ℂ | ‖f z‖ ≤ C} ∈ cocompact ℂ := by
    have hb' : ∀ᶠ z in cocompact ℂ,‖f z‖ ≤ C := by
      simpa only [Metric.cobounded_eq_cocompact] using hb
    filter_upwards [hb'] with z hz
    simpa only [Set.mem_ofPred_eq] using hz
  obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
  have hsub : range f ⊆ f '' K ∪ closedBall (0 : ℂ) C := by
    rintro w ⟨z,rfl⟩
    by_cases hz : z ∈ K
    · exact Or.inl (mem_image_of_mem f hz)
    · right
      simpa only [mem_closedBall,dist_zero_right,Set.mem_ofPred_eq] using hKs hz
  have hbounded : IsBounded (range f) :=
    (((hK.image hf.continuous).isBounded).union (isBounded_closedBall : IsBounded (closedBall (0 : ℂ) C))).subset hsub
  funext z
  exact hf.apply_eq_apply_of_bounded hbounded z 0

/-- The classical polynomial-growth form of Liouville. Repeated existing
analytic divided differences lower the growth power, so this uses no
unproved coefficient estimate or general entire-polynomial premise. -/
theorem entire_polynomial_of_eventual_power_bound
    (n : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (C : ℝ)
    (hb : ∀ᶠ z in cobounded ℂ,‖f z‖ ≤ C * ‖z‖^n) :
    ∃ p : ℂ[X],f = fun z => p.eval z := by
  induction n generalizing f C with
  | zero =>
    have hc : f = Function.const ℂ (f 0) := entire_eq_const_of_eventually_norm_bounded hf C
      (by simpa only [pow_zero,mul_one] using hb)
    refine ⟨Polynomial.C (f 0),?_⟩
    funext z
    simpa using congrFun hc z
  | succ n ih =>
    let g := dslope f 0
    have hg : Differentiable ℂ g := analyticOnNhd_univ_iff_differentiable.mp
      (FunctionTheory.analyticOnNhd_dslope (analyticOnNhd_univ_iff_differentiable.mpr hf) 0)
    have hgrowth : ∀ᶠ z in cobounded ℂ,‖g z‖ ≤ (C+‖f 0‖) * ‖z‖^n := by
      filter_upwards [hb,tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz hz1
      have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz1)
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hp : 1 ≤ ‖z‖^(n+1) := one_le_pow₀ hz1
      have hsum : ‖f z‖+‖f 0‖ ≤ (C+‖f 0‖)*‖z‖^(n+1) := by
        nlinarith [norm_nonneg (f 0)]
      calc
        _ = ‖f z-f 0‖/‖z‖ := by
          dsimp only [g]
          rw [dslope_of_ne f hz0,slope_def_module,sub_zero,norm_smul,norm_inv,inv_mul_eq_div]
        _ ≤ (‖f z‖+‖f 0‖)/‖z‖ :=
          div_le_div_of_nonneg_right (norm_sub_le _ _) hzn.le
        _ ≤ ((C+‖f 0‖)*‖z‖^(n+1))/‖z‖ := div_le_div_of_nonneg_right hsum hzn.le
        _ = _ := by rw [pow_succ,←mul_assoc,mul_div_cancel_right₀ _ hzn.ne']
    obtain ⟨p,hp⟩ := ih hg (C+‖f 0‖) hgrowth
    refine ⟨Polynomial.C (f 0)+X*p,?_⟩
    funext z
    simp only [eval_add,eval_C,eval_mul,eval_X]
    have hrec : z*g z = f z-f 0 := by
      simpa only [sub_zero,smul_eq_mul,g] using sub_smul_dslope f 0 z
    rw [hp] at hrec
    linear_combination -hrec
end MCWDClassification
