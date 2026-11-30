module
public import MCWDClassification.AnalyticFibreMultiplicityMonotonicity
public import Mathlib.Algebra.BigOperators.Finprod
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification
/-- The actual weighted finite fibre as a finite-support sum. Infinite
local order, if present, remains visible in the summands. -/
theorem fibreMultiplicity_eq_finsum_fibre {f : ℂ → ℂ} {C : Set ℂ} {y : ℂ}
    (hfin : (C ∩ f ⁻¹' {y}).Finite) :
    fibreMultiplicity f C y = ∑ᶠ z ∈ C ∩ f ⁻¹' {y},localMultiplicity f z := by
  rw [fibreMultiplicity_eq_sum_of_finite hfin,finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- Disjoint ACTUAL finite fibre pieces add with their full analytic orders.
Only a geometric fibre partition is input, not a weighted-count certificate. -/
theorem fibreMultiplicity_eq_sum_of_finite_fibre_partition {β : Type*} [Fintype β]
    {f : ℂ → ℂ} {C : Set ℂ} {y : ℂ} (A : β → Set ℂ)
    (hfin : (C ∩ f ⁻¹' {y}).Finite) (hsub : ∀ i,A i ⊆ C)
    (hcover : C ∩ f ⁻¹' {y} = ⋃ i,A i ∩ f ⁻¹' {y})
    (hdis : Pairwise (fun i j => Disjoint (A i ∩ f ⁻¹' {y}) (A j ∩ f ⁻¹' {y}))) :
    fibreMultiplicity f C y = ∑ i : β,fibreMultiplicity f (A i) y := by
  have hparts (i : β) : (A i ∩ f ⁻¹' {y}).Finite :=
    hfin.subset (inter_subset_inter_left _ (hsub i))
  rw [fibreMultiplicity_eq_finsum_fibre hfin,hcover,finsum_mem_iUnion hdis hparts,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun i _ => (fibreMultiplicity_eq_finsum_fibre (hparts i)).symm)
end MCWDClassification
