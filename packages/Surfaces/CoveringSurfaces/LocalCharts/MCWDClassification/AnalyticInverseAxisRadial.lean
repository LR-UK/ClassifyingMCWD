module
public import MCWDClassification.AnalyticHalfBranchRadialMonotonicity
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Analytic.Linear
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- The actual scaled inverse-axis parameter has nonzero REAL derivative.
Local injectivity of the retained inverse chart supplies its nonzero complex
derivative; the existing complex-to-real chain rule supplies the formula. -/
theorem analytic_inverse_axis_deriv_ne_zero
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    {r t : ℝ} (hr : r ≠ 0)
    (ht : (((r*t : ℝ) : ℂ)*Complex.I) ∈ e.target) :
    deriv (fun s : ℝ => e.symm (((r*s : ℝ) : ℂ)*Complex.I)) t =
      deriv e.symm (((r*t : ℝ) : ℂ)*Complex.I) * ((r : ℂ)*Complex.I) ∧
    deriv (fun s : ℝ => e.symm (((r*s : ℝ) : ℂ)*Complex.I)) t ≠ 0 := by
  have hd := TauCeti.deriv_ne_zero_of_injOn hei.differentiableOn e.open_target e.symm.injOn ht
  have hline : HasDerivAt (fun z : ℂ => (r : ℂ)*z*Complex.I)
      ((r : ℂ)*Complex.I) (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).const_mul (r : ℂ)).mul_const Complex.I
  have houter : HasDerivAt e.symm (deriv e.symm (((r*t : ℝ) : ℂ)*Complex.I))
      ((r : ℂ)*(t : ℂ)*Complex.I) := by
    simpa only [Complex.ofReal_mul] using (hei _ ht).differentiableAt.hasDerivAt
  have hh := (houter.comp (t : ℂ) hline).comp_ofReal
  have heq : deriv (fun s : ℝ => e.symm (((r*s : ℝ) : ℂ)*Complex.I)) t =
      deriv e.symm (((r*t : ℝ) : ℂ)*Complex.I) * ((r : ℂ)*Complex.I) := by
    simpa only [Function.comp_def, Complex.ofReal_mul] using hh.deriv
  exact ⟨heq,heq ▸ mul_ne_zero hd (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)⟩

/-- Actual inverse-axis parameters are real analytic at every parameter
whose coordinate lies in the inverse chart target. -/
theorem analytic_inverse_axis_analyticAt
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    {r t : ℝ} (ht : (((r*t : ℝ) : ℂ)*Complex.I) ∈ e.target) :
    AnalyticAt ℝ (fun s : ℝ => e.symm (((r*s : ℝ) : ℂ)*Complex.I)) t := by
  have hl : AnalyticAt ℝ (fun s : ℝ => (((r*s : ℝ) : ℂ)*Complex.I)) t := by
    exact ((Complex.ofRealCLM.analyticAt (r*t)).comp
      ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => r) t).mul analyticAt_id)).mul analyticAt_const
  exact ((hei _ ht).restrictScalars (𝕜 := ℝ)).comp
    (f := fun s : ℝ => (((r*s : ℝ) : ℂ)*Complex.I)) hl

/-- Thin actual-chart specialization of the radial theorem: regular velocity
is DERIVED from the chart, not supplied. The curve and centre are retained. -/
theorem analytic_inverse_axis_unique_small_circle
    (e : OpenPartialHomeomorph ℂ ℂ) {p : ℂ}
    (hp : p ∈ e.source) (he0 : e p = 0)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    {r b : ℝ} (hr : r ≠ 0) (hb : 0 < b) :
    let γ := fun t : ℝ => e.symm (((r*t : ℝ) : ℂ)*Complex.I)
    γ 0 = p ∧ AnalyticAt ℝ γ 0 ∧ deriv γ 0 ≠ 0 ∧
    ∃ a ρ : ℝ, 0 < a ∧ a ≤ b ∧ 0 < ρ ∧
      AnalyticOnNhd ℝ γ (Icc 0 a) ∧
      StrictMonoOn (fun t => ‖γ t - p‖) (Icc 0 a) ∧
      ∀ ε ∈ Ioo 0 ρ,
        (∃! t : ℝ, t ∈ Ioo 0 a ∧ γ t ∈ sphere p ε) ∧
        ∃! w : ℂ, w ∈ γ '' Ioo 0 a ∧ w ∈ sphere p ε := by
  dsimp only
  have hz : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source hp
  have ht : (((r*(0 : ℝ) : ℝ) : ℂ)*Complex.I) ∈ e.target := by simpa using hz
  have hzero : e.symm (((r*(0 : ℝ) : ℝ) : ℂ)*Complex.I) = p := by
    simpa [he0] using e.left_inv hp
  have ha := analytic_inverse_axis_analyticAt e hei ht
  have hd := (analytic_inverse_axis_deriv_ne_zero e hei hr ht).2
  refine ⟨hzero,ha,hd,?_⟩
  simpa only [hzero] using analytic_half_branch_unique_small_circle_intersection ha hd hb

end MCWDClassification
