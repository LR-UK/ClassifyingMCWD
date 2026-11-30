module
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory Function
noncomputable section
namespace MCWDClassification

/-- Countably many pairwise disjoint ACTUAL source carriers whose images
are conull yield infinitely many actual preimages almost everywhere. The
source witnesses and their injectivity are constructed, not assumed. -/
theorem ae_infinite_fibres_of_disjoint_conull_source_carriers
    (f : ℂ → ℂ) (U : Set ℂ) (A : ℕ → Set ℂ) (μ : Measure ℂ)
    (hAU : ∀ n, A n ⊆ U) (hpair : Pairwise (fun n m => Disjoint (A n) (A m)))
    (hae : ∀ n, ∀ᵐ y : ℂ ∂μ, ∃ x ∈ A n, f x = y) :
    ∀ᵐ y : ℂ ∂μ, {x ∈ U | f x = y}.Infinite := by
  filter_upwards [ae_all_iff.mpr hae] with y hy
  choose x hxA hxy using hy
  have hinj : Injective x := by
    intro n m hnm
    by_contra hne
    exact disjoint_left.mp (hpair hne) (hxA n) (hnm.symm ▸ hxA m)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro w ⟨n,rfl⟩
  exact ⟨hAU n (hxA n),hxy n⟩

end MCWDClassification
