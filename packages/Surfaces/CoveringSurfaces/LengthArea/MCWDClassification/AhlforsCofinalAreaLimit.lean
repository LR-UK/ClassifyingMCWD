module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace MCWDClassification
/-- The final fixed-target limit in Bolsch Lemma5: the actual cofinal
length/area ratio removes the relative-boundary error. No convergence or
boundedness of the areas is assumed; monotonicity at the ORIGINAL radius
and cofinality supply the comparison at each fixed cutoff. -/
theorem area_bound_of_cofinal_relative_principal_estimate
    {I : ℝ → ℝ} {r : ℕ → ℝ} {L : ℕ → ℝ} {q C h : ℝ}
    (hI : Monotone I) (hr : Tendsto r atTop atTop) (hq : 0 < q) (hC : 0 ≤ C)
    (hrel : Tendsto (fun k => L k / I (r k)) atTop (𝓝 0))
    (hprincipal : ∀ᶠ k in atTop,q * I (r k) ≤ C + h * L k) :
    ∀ R : ℝ,q * I R ≤ C := by
  intro R
  by_cases hIR : I R ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hq.le hIR).trans hC
  have hIRpos : 0 < I R := lt_of_not_ge hIR
  have ht : Tendsto (fun k => q - h * (L k / I (r k))) atTop (𝓝 q) := by
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hrel)
  have hbound : ∀ᶠ k in atTop,(q - h * (L k / I (r k))) * I R ≤ C := by
    filter_upwards [hprincipal,hr.eventually (eventually_ge_atTop R),
      ht.eventually (eventually_gt_nhds hq)] with k hk hRk hcoef
    have hcomp : I R ≤ I (r k) := hI hRk
    have hne : I (r k) ≠ 0 := (hIRpos.trans_le hcomp).ne'
    calc
      _ ≤ (q - h * (L k / I (r k))) * I (r k) :=
        mul_le_mul_of_nonneg_left hcomp hcoef.le
      _ = q * I (r k) - h * L k := by field_simp
      _ ≤ C := by linarith
  exact le_of_tendsto (ht.mul_const (I R)) hbound
end MCWDClassification
