module
public import MCWDClassification.AnalyticParallelBankVariation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace MCWDClassification
/-- Sum the GENUINE individual spherical-variation budgets, retaining any
selected subset of the original finite bank labels. Total error follows
from those metric bounds, never from C0 proximity alone. -/
theorem finite_bank_variation_subset_total_error
    {κ : Type*} [Fintype κ] (γ : κ → ℝ → ℂ) (u v : κ → ℝ)
    (Λ : κ → ℝ≥0∞) (τ ε : ℝ) (hτ : 0 ≤ τ) (hlen : ∀ z : κ,u z ≤ v z)
    (hbudget : τ * (∑ z : κ,(v z-u z)) ≤ ε)
    (hvar : ∀ z,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
      (Icc (u z) (v z)) ≤ Λ z+ENNReal.ofReal (τ*(v z-u z))) :
    ∀ J : Finset κ,
      (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
        (Icc (u z) (v z))) ≤ (∑ z ∈ J,Λ z)+ENNReal.ofReal ε := by
  classical
  intro J
  have hn (z : κ) : 0 ≤ τ*(v z-u z) := mul_nonneg hτ (sub_nonneg.mpr (hlen z))
  have hs : (∑ z ∈ J,τ*(v z-u z)) ≤ ε := by
    calc
      (∑ z ∈ J,τ*(v z-u z)) ≤ ∑ z : κ,τ*(v z-u z) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun z _ _ => hn z)
      _ = τ*(∑ z : κ,(v z-u z)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := hbudget
  calc
    (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ))
      (Icc (u z) (v z))) ≤ ∑ z ∈ J,(Λ z+ENNReal.ofReal (τ*(v z-u z))) :=
      Finset.sum_le_sum (fun z _ => hvar z)
    _ = (∑ z ∈ J,Λ z)+ENNReal.ofReal (∑ z ∈ J,τ*(v z-u z)) := by
      rw [Finset.sum_add_distrib,ENNReal.ofReal_sum_of_nonneg (fun z _ => hn z)]
    _ ≤ (∑ z ∈ J,Λ z)+ENNReal.ofReal ε :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal hs)
end MCWDClassification
