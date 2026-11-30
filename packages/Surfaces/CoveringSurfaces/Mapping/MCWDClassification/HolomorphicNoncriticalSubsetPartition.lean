module
public import MCWDClassification.HolomorphicRegularInjectivePartition
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
open Set Function MeasureTheory
namespace MCWDClassification

/-- A measurable NONCRITICAL subset of an actual holomorphic source has a
constructed countable disjoint measurable injective partition. All image
pieces are measurable by the existing injective continuous-image theorem. -/
theorem exists_injective_measurable_partition_of_noncritical_subset
    {f : ℂ → ℂ} {U S : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) (hreg : ∀ z ∈ S, deriv f z ≠ 0) :
    ∃ A : ℕ → Set ℂ,
      (∀ n, MeasurableSet (A n)) ∧ (∀ n, A n ⊆ S) ∧
      (∀ n, InjOn f (A n)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ n, A n) = S ∧ ∀ n, MeasurableSet (f '' A n) := by
  obtain ⟨P,hPm,hPsub,hPi,hPd,hPc⟩ :=
    exists_measurable_injective_partition_of_holomorphic_regular_set hU hf
  let A : ℕ → Set ℂ := fun n => S ∩ P n
  have hAm (n : ℕ) : MeasurableSet (A n) := hS.inter (hPm n)
  have hAs (n : ℕ) : A n ⊆ S := inter_subset_left
  have hAi (n : ℕ) : InjOn f (A n) := (hPi n).mono inter_subset_right
  refine ⟨A,hAm,hAs,hAi,?_,?_,?_⟩
  · intro i j hij
    exact (hPd hij).mono inter_subset_right inter_subset_right
  · apply Subset.antisymm
    · exact iUnion_subset hAs
    · intro z hz
      have hzP : z ∈ ⋃ n, P n := hPc.symm ▸ ⟨hSU hz,hreg z hz⟩
      obtain ⟨n,hzn⟩ := mem_iUnion.mp hzP
      exact mem_iUnion.mpr ⟨n,hz,hzn⟩
  · intro n
    exact (hAm n).image_of_continuousOn_injOn
      (hf.continuousOn.mono ((hAs n).trans hSU)) (hAi n)
end MCWDClassification