module
public import MCWDClassification.EntirePolynomialGrowth
public import MCWDClassification.MeromorphicInfinityGrowth
public import FunctionTheory.Meromorphic.CompactDecomposition
@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Polynomial Bornology Complex
open scoped Topology
namespace MCWDClassification
/-- Public adapter for the existing private FunctionTheory polynomial
inverse-coordinate calculation (RationalInfinity). The finite polynomial
induction is retained verbatim in substance; no dependency source is edited. -/
theorem polynomial_inverse_meromorphic_at_zero (p : ℂ[X]) :
    MeromorphicAt (fun z : ℂ => p.eval z⁻¹) 0 := by
  have hi : MeromorphicAt (fun z : ℂ => z⁻¹) 0 := by fun_prop
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial] using
      (analyticAt_const.meromorphicAt.fun_mul (hi.fun_pow n) :
        MeromorphicAt (fun z : ℂ => a * (z⁻¹)^n) 0)

/-- A meromorphic plane function extending meromorphically at infinity is
rational in the EXISTING FunctionTheory germ-based sense. Existing compact
polynomial clearing, the derived infinity bound and native Liouville are
reused. No finiteness of poles, entire numerator, growth bound or rational
representation is assumed. Arbitrary values at finite poles are harmless. -/
theorem rational_meromorphic_of_meromorphic_inverse_zero
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (hInf : MeromorphicAt (fun z : ℂ => f z⁻¹) 0) :
    FunctionTheory.IsRationalMeromorphic f := by
  classical
  have htail : ∀ᶠ z in cocompact ℂ,AnalyticAt ℂ f z := by
    simpa only [Metric.cobounded_eq_cocompact] using
      eventually_analyticAt_of_meromorphic_inverse_zero hInf
  have hs : {z : ℂ | AnalyticAt ℂ f z} ∈ cocompact ℂ := by
    filter_upwards [htail] with z hz
    simpa only [Set.mem_ofPred_eq] using hz
  obtain ⟨K,hK,hKs⟩ := mem_cocompact.mp hs
  obtain ⟨s,m,hq,hroots,hF⟩ := FunctionTheory.exists_polynomial_clearing_singularities hK
    (fun z _ => hf z (mem_univ z))
  let q := FunctionTheory.vanishingPolynomial s m
  let F := fun z : ℂ => q.eval z*f z
  have hFa : AnalyticOnNhd ℂ F univ := by
    intro z _
    by_cases hz : z ∈ K
    · exact hF z hz
    · have hfz : AnalyticAt ℂ f z := by
        simpa only [Set.mem_ofPred_eq] using hKs hz
      exact (AnalyticOnNhd.eval_polynomial q z (mem_univ z)).mul hfz
  have hFinf : MeromorphicAt (fun z : ℂ => F z⁻¹) 0 :=
    (polynomial_inverse_meromorphic_at_zero q).fun_mul hInf
  obtain ⟨n,C,_hC,hgrowth⟩ := meromorphic_inverse_zero_eventual_power_bound hFinf
  obtain ⟨p,hp⟩ := entire_polynomial_of_eventual_power_bound n
    (analyticOnNhd_univ_iff_differentiable.mp hFa) C hgrowth
  refine ⟨p,q,hq,?_⟩
  intro a
  filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hq).filter_mono (nhdsNE_le_cofinite a)]
    with z hz
  apply (eq_div_iff hz).mpr
  have heq : q.eval z*f z = p.eval z := congrFun hp z
  simpa only [mul_comm] using heq

/-- The transcendental hypothesis already used in the manuscript excludes
meromorphic extension at infinity, supplying the missing classical
nonrational/essential-infinity interface without a separate assumption. -/
theorem not_meromorphic_inverse_zero_of_nonrational
    {f : ℂ → ℂ} (hf : MeromorphicOn f univ)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f) :
    ¬ MeromorphicAt (fun z : ℂ => f z⁻¹) 0 :=
  fun hInf => htrans (rational_meromorphic_of_meromorphic_inverse_zero hf hInf)

/-- For a NORMAL meromorphic representative, rational germs give actual
rational values off a finite denominator zero set, hence the inverse germ
at0 is meromorphic. The normality assumption prevents arbitrary pole-point
values from being mistaken for a global infinity extension. -/
theorem meromorphic_inverse_zero_of_normal_rational
    {f : ℂ → ℂ} (hf : MeromorphicNFOn f univ)
    (hR : FunctionTheory.IsRationalMeromorphic f) :
    MeromorphicAt (fun z : ℂ => f z⁻¹) 0 := by
  obtain ⟨p,q,hq,heq⟩ := hR
  have hqevent : ∀ᶠ z : ℂ in cobounded ℂ,q.eval z ≠ 0 := by
    simpa only [Metric.cobounded_eq_cocompact] using
      (Polynomial.eventually_eval_ne_zero_cofinite hq).filter_mono
        (Filter.cocompact_le_cofinite : cocompact ℂ ≤ Filter.cofinite)
  have hfg : f =ᶠ[cobounded ℂ] (fun z => p.eval z/q.eval z) := by
    filter_upwards [hqevent] with z hz
    have hpA : AnalyticAt ℂ (fun w => p.eval w) z :=
      AnalyticOnNhd.eval_polynomial p z (mem_univ z)
    have hqA : AnalyticAt ℂ (fun w => q.eval w) z :=
      AnalyticOnNhd.eval_polynomial q z (mem_univ z)
    exact (((hf (mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hpA.div hqA hz).meromorphicNFAt).mp (heq z)).eq_of_nhds
  have hnear : (fun z : ℂ => f z⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => p.eval z⁻¹/q.eval z⁻¹) := by
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually hfg] with z hz
    simpa only [Set.mem_ofPred_eq,Function.comp_apply] using hz
  exact ((polynomial_inverse_meromorphic_at_zero p).div
    (polynomial_inverse_meromorphic_at_zero q)).congr hnear.symm

/-- Classical meromorphic-sphere classification in the project's existing
normal plane convention: rationality is equivalent to meromorphic extension
in the inverse coordinate at infinity. No Great Picard theorem is used. -/
theorem normal_meromorphic_rational_iff_meromorphic_inverse_zero
    {f : ℂ → ℂ} (hf : MeromorphicNFOn f univ) :
    FunctionTheory.IsRationalMeromorphic f ↔
      MeromorphicAt (fun z : ℂ => f z⁻¹) 0 :=
  ⟨meromorphic_inverse_zero_of_normal_rational hf,
    rational_meromorphic_of_meromorphic_inverse_zero hf.meromorphicOn⟩
end MCWDClassification
