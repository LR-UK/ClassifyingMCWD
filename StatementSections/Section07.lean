module
public import StatementSections.Section06
public import DefinitionSections.Section07

/-!
# Statement companion — Section 7

Source: source/MCWD.pdf.
This file preserves the paper's statements for reading and checking.
The deliberate sorry placeholders are statement-only; SectionSolutions.lean supplies
the corresponding proved declarations. This file is not selected by the
introduction-only Palomar Comparator configuration and is not a proof dependency.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace MeasureTheory MCWDClassification AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal BigOperators

/-! ## Section 7 -/

/- Paper 7.1; source/MCWD.pdf.
A locally but not globally eventually isometric model

   There exist sequences (bₙ)ₙ₌₀^∞
      of degree 2 Blaschke products 𝔻→𝔻
     and (Uₙ)ₙ₌₀^∞ of subdomains of 𝔻 with 0∈ Uₙ for all n≥ 0 such that:

        (1) bₙ|_(U_n): Uₙ→ Uₙ₊₁ is a degree two covering map and bₙ(0)=0 for all n≥ 0;
        (2) there is an increasing sequence (rₙ)ₙ₌₀^∞ with rₙ↗ 1
         such that  bₙ|_(D(0,r_n)) is injective, for all n≥ 0.
-/
theorem proposition_7_1 :
    ∃ b : ℕ → FunctionTheory.FiniteBlaschkeProduct,
    ∃ U : ℕ → Set ℂ, ∃ r : ℕ → ℝ,
      (∀ n, (b n).degreePred + 1 = 2) ∧
      (∀ n, U n ⊆ Metric.ball (0 : ℂ) 1 ∧ IsOpen (U n) ∧
        IsConnected (U n) ∧ (0 : ℂ) ∈ U n) ∧
      (∀ n, (b n).eval 0 = 0) ∧
      (∀ n, ∃ g : U n → U (n + 1),
        (∀ z, (g z : ℂ) = (b n).eval z) ∧ IsCoveringMap g ∧
          ∀ y : U (n + 1), (g ⁻¹' {y}).ncard = 2) ∧
      StrictMono r ∧ (∀ n, r n ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ n, InjOn (b n).eval (Metric.ball (0 : ℂ) (r n)) := by
  sorry


end MCWDClassificationPalomar
