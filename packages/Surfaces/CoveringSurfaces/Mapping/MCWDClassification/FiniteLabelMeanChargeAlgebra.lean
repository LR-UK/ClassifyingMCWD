module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators
namespace MCWDClassification

/-- Ahlfors §15's distinguished-edge estimate from ORDINARY pairwise
label-mean comparisons. The exact q−1 error is retained. -/
theorem finite_label_mean_distinguished_weight_bound
    {ι : Type*} [Fintype ι] (i : ι) (μ : ι → ℝ) (w ε : ℝ)
    (hw : w ≤ μ i) (hcompare : ∀ j, |μ i - μ j| ≤ ε) :
    (Fintype.card ι : ℝ) * w ≤ (∑ j, μ j) + ((Fintype.card ι : ℝ)-1)*ε := by
  classical
  have hs : (∑ j ∈ Finset.univ.erase i, w) ≤
      ∑ j ∈ Finset.univ.erase i, (μ j + ε) := by
    apply Finset.sum_le_sum
    intro j _
    have hh := (abs_le.mp (hcompare j)).2
    linarith
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ)-1 := by
    rw [Nat.cast_sub hcard,Nat.cast_one]
  have hsum := Finset.sum_erase_add (s := Finset.univ) μ (Finset.mem_univ i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,nsmul_eq_mul,hcast] at hs
  linarith

/-- If one label is missing from the retained edges at a low core vertex,
pairwise ORIGINAL means bound its retained incidence weight by that missing
ORIGINAL mean plus the exact q−1 error. -/
theorem finite_label_mean_missing_label_bound
    {ι : Type*} [Fintype ι] (i : ι) (μ ν : ι → ℝ) (ε : ℝ)
    (hmissing : ν i = 0) (hsub : ∀ j, ν j ≤ μ j)
    (hcompare : ∀ j, |μ j - μ i| ≤ ε) :
    (∑ j, ν j) ≤ ((Fintype.card ι : ℝ)-1)*μ i + ((Fintype.card ι : ℝ)-1)*ε := by
  classical
  have hs : (∑ j ∈ Finset.univ.erase i, ν j) ≤
      ∑ j ∈ Finset.univ.erase i, (μ i + ε) := by
    apply Finset.sum_le_sum
    intro j _
    have hh := (abs_le.mp (hcompare j)).2
    linarith [hsub j]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ)-1 := by
    rw [Nat.cast_sub hcard,Nat.cast_one]
  have hsum := Finset.sum_erase_add (s := Finset.univ) ν (Finset.mem_univ i)
  rw [hmissing,add_zero] at hsum
  rw [←hsum]
  simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,nsmul_eq_mul,hcast] at hs
  nlinarith

end MCWDClassification
