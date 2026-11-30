module
public import MCWDClassification.BolschAreaPrimitiveDivergence
public import MCWDClassification.BolschLargeGoodRadii
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace MCWDClassification

/-- The small length/area ratio conclusion of Bolsch's Lemma3 at the calculus
level. Monotonicity, positivity and the a.e. polar squared-length estimate are
explicit intermediate inputs, to be derived for the actual cut domains.
The proof retains the source fixed-anchor primitive and exponent3/4; the
original area is not assumed absolutely continuous or of finite total mass. -/
theorem bolsch_exists_large_small_length_area_ratio {I L : ℝ → ℝ}
    {P : ℝ → Prop} {a : ℝ} (hI : Monotone I) (ha : 0 < a) (hIa : 0 < I a)
    (hcs : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t)
    (hP : ∀ᵐ t : ℝ, P t) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ r ≥ R, a ≤ r ∧ P r ∧ L r / I r < ε := by
  classical
  by_contra hn
  push Not at hn
  let A : ℝ := max R a
  have hAa : a ≤ A := le_max_right _ _
  have hAR : R ≤ A := le_max_left _ _
  have hA : 0 < A := ha.trans_le hAa
  let δ : ℝ := ε * I a
  have hδ : 0 < δ := mul_pos hε hIa
  have hL : ∀ᵐ t : ℝ, A ≤ t → δ ≤ L t := by
    filter_upwards [hP] with t htP ht
    have hta : a ≤ t := hAa.trans ht
    have hIt : 0 < I t := hIa.trans_le (hI hta)
    have hb := (le_div_iff₀ hIt).mp (hn t (hAR.trans ht) hta htP)
    exact (mul_le_mul_of_nonneg_left (hI hta) hε.le).trans hb
  have hcsA : ∀ᵐ t : ℝ, A ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv I t := by
    filter_upwards [hcs] with t ht htA
    exact ht (hAa.trans htA)
  have hd := bolsch_area_derivative_lower_bound_of_length hA hδ hL hcsA
  let J : ℝ → ℝ := fun r => ∫ t in a..r, deriv I t
  have hJtop : Tendsto J atTop atTop :=
    bolsch_derivative_primitive_tendsto_atTop hI a hA (by positivity) hd
  obtain ⟨B, hBA, hJB⟩ := ((eventually_ge_atTop A).and
    (hJtop.eventually (eventually_gt_atTop 0))).exists
  have hBa : a ≤ B := hAa.trans hBA
  have hB : 0 < B := ha.trans_le hBa
  have hJmono : Monotone J := bolsch_derivative_primitive_monotone hI a
  have hJAC : ∀ b ≥ B, AbsolutelyContinuousOnInterval J B b := by
    intro b hb
    apply (bolsch_derivative_primitive_absolutelyContinuous hI a b).mono
    rw [uIcc_of_le hb, uIcc_of_le (hBa.trans hb)]
    exact Icc_subset_Icc hBa le_rfl
  have hJcs : ∀ᵐ t : ℝ, B ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * deriv J t := by
    filter_upwards [hcs, bolsch_derivative_primitive_ae_hasDerivAt_global hI a]
      with t htcs htd ht
    rw [show deriv J t = deriv I t from htd.deriv]
    exact htcs (hBa.trans ht)
  have hpow : Tendsto (fun r => (J r) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hJtop
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hpow.eventually (eventually_lt_nhds hε))
  obtain ⟨r, hr, hBr, hrP, hrg⟩ := bolsch_exists_large_good_radius hB hJB
    (hJmono.monotoneOn _) hJAC hJcs hP (max T R)
  have hra : a ≤ r := hBa.trans hBr
  have hJr : 0 < J r := hJB.trans_le (hJmono hBr)
  have hIr : 0 < I r := hIa.trans_le (hI hra)
  have hJI : J r ≤ I r := by
    have hb := (bolsch_derivative_primitive_bounds hI hra).2
    change J r ≤ I r - I a at hb
    linarith
  apply (not_lt_of_ge (hn r ((le_max_right T R).trans hr) hra hrP))
  calc
    L r / I r < (J r) ^ (3 / 4 : ℝ) / I r := div_lt_div_of_pos_right hrg hIr
    _ ≤ (J r) ^ (3 / 4 : ℝ) / J r :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hJr.le _) hJr hJI
    _ = (J r) ^ (-1 / 4 : ℝ) := by
      have he := Real.rpow_sub hJr (3 / 4 : ℝ) 1
      norm_num at he
      simpa only [neg_div] using he.symm
    _ < ε := hT r ((le_max_left T R).trans hr)

end MCWDClassification
