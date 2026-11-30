module
public import FunctionTheory.Meromorphic.RationalInfinity
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Polynomial Bornology
open scoped Topology
namespace MCWDClassification
/-- A meromorphic germ at infinity supplies an ACTUAL eventual polynomial
norm bound on the plane. The exponent and positive bound are constructed
from the defining analytic clearing power at the inverse-coordinate origin. -/
theorem meromorphic_inverse_zero_eventual_power_bound
    {f : ℂ → ℂ} (hf : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∃ (n : ℕ) (C : ℝ),0 < C ∧ ∀ᶠ z in cobounded ℂ,‖f z‖ ≤ C*‖z‖^n := by
  obtain ⟨n,h⟩ := hf
  let H := fun w : ℂ => w^n*f w⁻¹
  have hH : AnalyticAt ℂ H 0 := by simpa only [sub_zero,smul_eq_mul] using h
  let C := ‖H 0‖+1
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ),‖H w‖ < C :=
    hH.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by dsimp only [C];linarith))
  refine ⟨n,C,by dsimp only [C];positivity,?_⟩
  filter_upwards [tendsto_inv₀_cobounded.eventually hnear,
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz hz1
  have hzn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hdiv : ‖f z‖/‖z‖^n < C := by
    simpa only [H,inv_inv,norm_mul,norm_pow,norm_inv,inv_pow,div_eq_inv_mul] using hz
  exact (div_le_iff₀ (pow_pos hzn n)).mp hdiv.le

/-- A meromorphic germ at infinity is analytic at EVERY sufficiently far
finite point; no eventual analyticity or finite-pole premise is assumed. -/
theorem eventually_analyticAt_of_meromorphic_inverse_zero
    {f : ℂ → ℂ} (hf : MeromorphicAt (fun w : ℂ => f w⁻¹) 0) :
    ∀ᶠ z in cobounded ℂ,AnalyticAt ℂ f z := by
  filter_upwards [tendsto_inv₀_cobounded'.eventually hf.eventually_analyticAt,
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz hz1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz1)
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) z := analyticAt_id.inv hz0
  simpa only [Function.comp_def,inv_inv] using hz.comp hi
end MCWDClassification
