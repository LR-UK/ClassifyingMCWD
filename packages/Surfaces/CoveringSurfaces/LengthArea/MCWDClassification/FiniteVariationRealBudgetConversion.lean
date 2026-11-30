module
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology ENNReal BigOperators
namespace MCWDClassification

/-- A finite upper bound on the LITERAL extended-real total proves every
summand finite before toReal is used. The real bound is max B 0, so no
unjustified nonnegativity of the auxiliary upper budget is required. -/
theorem finite_ennreal_total_real_dictionary
    {I : Type*} [Fintype I] (v : I → ℝ≥0∞) (B : ℝ)
    (hTotal : (∑ i,v i) ≤ ENNReal.ofReal B) :
    (∀ i,v i ≠ ∞) ∧ (∀ i,0 ≤ (v i).toReal) ∧
      (∀ i,ENNReal.ofReal (v i).toReal = v i) ∧
      (∑ i,(v i).toReal) ≤ max B 0 := by
  classical
  have hfinite (i : I) : v i ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)).trans hTotal)
  refine ⟨hfinite,(fun _ => ENNReal.toReal_nonneg),(fun i => ENNReal.ofReal_toReal (hfinite i)),?_⟩
  rw [← ENNReal.toReal_sum (fun i _ => hfinite i)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hTotal

/-- A varying finite family of EXACT extended-real variations supplies
nonnegative real budgets with exact ofReal equality and the same asymptotic
TOTAL budget. No per-curve or per-level limit is an input. -/
theorem finite_varying_ennreal_asymptotic_real_budgets
    (I : ℕ → Type) [∀ n,Fintype (I n)] (v : ∀ n,I n → ℝ≥0∞)
    (B : ℕ → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hTotal : ∀ n,(∑ i,v n i) ≤ ENNReal.ofReal (B n))
    (hBudget : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,B n ≤ P+ε) :
    let L : ∀ n,I n → ℝ := fun n i => (v n i).toReal
    (∀ n i,v n i ≠ ∞) ∧ (∀ n i,0 ≤ L n i) ∧
      (∀ n i,ENNReal.ofReal (L n i) = v n i) ∧
      (∀ n,(∑ i,L n i) ≤ max (B n) 0) ∧
      ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,(∑ i,L n i) ≤ P+ε := by
  have hdata (n : ℕ) := finite_ennreal_total_real_dictionary (v n) (B n) (hTotal n)
  refine ⟨fun n => (hdata n).1,fun n => (hdata n).2.1,
    fun n => (hdata n).2.2.1,fun n => (hdata n).2.2.2,?_⟩
  intro ε hε
  filter_upwards [hBudget ε hε] with n hn
  exact (hdata n).2.2.2.trans (max_le hn (add_nonneg hP hε.le))

/-- Finite canonical levels are flattened by the LITERAL Sigma index.
The original varying local indices and variations are retained unchanged;
all finiteness, exact real conversion and the TOTAL bound are derived.
The empty level or local families are included. -/
theorem finite_level_ennreal_asymptotic_real_budgets
    {M : ℕ} (I : Fin M → ℕ → Type) [∀ j n,Fintype (I j n)]
    (v : ∀ j n,I j n → ℝ≥0∞) (B : ℕ → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hTotal : ∀ n,(∑ j : Fin M,∑ i,v j n i) ≤ ENNReal.ofReal (B n))
    (hBudget : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,B n ≤ P+ε) :
    let L : ∀ j n,I j n → ℝ := fun j n i => (v j n i).toReal
    (∀ j n i,v j n i ≠ ∞) ∧ (∀ j n i,0 ≤ L j n i) ∧
      (∀ j n i,ENNReal.ofReal (L j n i) = v j n i) ∧
      (∀ n,(∑ j : Fin M,∑ i,L j n i) ≤ max (B n) 0) ∧
      ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,(∑ j : Fin M,∑ i,L j n i) ≤ P+ε := by
  classical
  let I' : ℕ → Type := fun n => Σ j : Fin M,I j n
  let v' : ∀ n,I' n → ℝ≥0∞ := fun n z => v z.1 n z.2
  have hTotal' (n : ℕ) : (∑ z : I' n,v' n z) ≤ ENNReal.ofReal (B n) := by
    simpa only [I',v',Fintype.sum_sigma] using hTotal n
  obtain ⟨hfinite,hNonneg,hExact,hRealTotal,hRealBudget⟩ :=
    finite_varying_ennreal_asymptotic_real_budgets I' v' B P hP hTotal' hBudget
  refine ⟨(fun j n i => hfinite n ⟨j,i⟩),(fun j n i => hNonneg n ⟨j,i⟩),
    (fun j n i => hExact n ⟨j,i⟩),?_,?_⟩
  · intro n
    simpa only [I',v',Fintype.sum_sigma] using hRealTotal n
  · intro ε hε
    filter_upwards [hRealBudget ε hε] with n hn
    simpa only [I',v',Fintype.sum_sigma] using hn
end MCWDClassification
