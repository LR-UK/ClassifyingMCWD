module
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology ENNReal BigOperators
namespace MCWDClassification

/-- The TWO literal semicircle charges per actual vertex collapse with
coefficient 8*pi. No bank, curve or length conclusion is an input. -/
theorem finite_level_two_semicircle_cost
    {M : ℕ} (Z : Fin M → Finset ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∑ k : Fin M,∑ _p ∈ Z k,∑ _s : Bool,ENNReal.ofReal (4*Real.pi*ρ)) =
      ENNReal.ofReal ((8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ) := by
  classical
  have h0 : 0 ≤ 4*Real.pi*ρ := by positivity
  have hreal : (∑ k : Fin M,∑ _p ∈ Z k,∑ _s : Bool,(4*Real.pi*ρ)) =
      (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    rw [← Finset.sum_mul]
    ring
  calc
    _ = ENNReal.ofReal (∑ k : Fin M,∑ _p ∈ Z k,∑ _s : Bool,(4*Real.pi*ρ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun s _ => h0)))]
      apply Finset.sum_congr rfl
      intro k _
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => Finset.sum_nonneg (fun s _ => h0))]
      apply Finset.sum_congr rfl
      intro p _
      exact (ENNReal.ofReal_sum_of_nonneg (fun s _ => h0)).symm
    _ = _ := congrArg ENNReal.ofReal hreal

/-- Collapse derived actual per-level bank/epsilon/TWO-semicircle bounds
and the ORIGINAL bank total into ONE finite extended-real budget. -/
theorem finite_level_bank_circle_total_bound
    {M : ℕ} (Z : Fin M → Finset ℂ) (v bank : Fin M → ℝ≥0∞)
    (freeL : ℝ≥0∞) (hfree : freeL ≠ ∞) (hbank : (∑ k,bank k) ≤ freeL)
    (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hlevel : ∀ k,v k ≤ bank k+ENNReal.ofReal ε+
      ∑ _p ∈ Z k,∑ _s : Bool,ENNReal.ofReal (4*Real.pi*ρ)) :
    (∑ k,v k) ≤ ENNReal.ofReal (freeL.toReal+(M : ℝ)*ε+
      (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ) := by
  classical
  have hError : (∑ _k : Fin M,ENNReal.ofReal ε) = ENNReal.ofReal ((M : ℝ)*ε) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hε)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hCircle := finite_level_two_semicircle_cost Z ρ hρ
  have hM : 0 ≤ (M : ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hC : 0 ≤ (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ := by positivity
  calc
    (∑ k,v k) ≤ ∑ k,(bank k+ENNReal.ofReal ε+
        ∑ _p ∈ Z k,∑ _s : Bool,ENNReal.ofReal (4*Real.pi*ρ)) :=
      Finset.sum_le_sum (fun k _ => hlevel k)
    _ = (∑ k,bank k)+ENNReal.ofReal ((M : ℝ)*ε)+
        ENNReal.ofReal ((8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hError,hCircle]
    _ ≤ freeL+ENNReal.ofReal ((M : ℝ)*ε)+
        ENNReal.ofReal ((8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ) :=
      add_le_add (add_le_add hbank le_rfl) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg hM) hC,
        ENNReal.ofReal_add ENNReal.toReal_nonneg hM,ENNReal.ofReal_toReal hfree]

/-- The explicit epsilon_n=1/(n+1) and ANY original radii tending to zero
make the literal real bank/circle upper budget asymptotic to ORIGINAL
freeL.toReal. No per-level budget limit or nonempty-family input is used. -/
theorem finite_level_bank_circle_real_budget_asymptotic
    {M : ℕ} (Z : Fin M → Finset ℂ) (freeL : ℝ≥0∞)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ δ : ℝ,0 < δ → ∀ᶠ n : ℕ in atTop,
      freeL.toReal+(M : ℝ)*(1/((n : ℝ)+1))+
        (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ n ≤ freeL.toReal+δ := by
  have hlim : Tendsto (fun n : ℕ => freeL.toReal+(M : ℝ)*(1/((n : ℝ)+1))+
      (8*Real.pi*(∑ k : Fin M,((Z k).card : ℝ)))*ρ n) atTop (𝓝 freeL.toReal) := by
    convert (tendsto_const_nhds.add (tendsto_const_nhds.mul
      tendsto_one_div_add_atTop_nhds_zero_nat)).add (tendsto_const_nhds.mul hρ) using 1
    simp
  intro δ hδ
  exact (hlim.eventually (eventually_lt_nhds (lt_add_of_pos_right freeL.toReal hδ))).mono
    (fun _ hn => hn.le)
end MCWDClassification
