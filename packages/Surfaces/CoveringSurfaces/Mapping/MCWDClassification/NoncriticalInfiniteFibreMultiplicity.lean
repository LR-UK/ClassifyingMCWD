module
public import MCWDClassification.HolomorphicFibreMultiplicity
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification

/-- Extended type cardinality is the supremum of the cardinalities of
actual finite selections. Mathlib's finite/infinite cardinal APIs retain
top, with no conversion of an infinite cardinal to a natural junk value. -/
theorem iSup_finset_card_eq_enat_card (X : Type*) :
    (⨆ s : Finset X, (s.card : ℕ∞)) = ENat.card X := by
  classical
  have hle (s : Finset X) : (s.card : ℕ∞) ≤ ENat.card X := by
    simpa only [ENat.card_eq_coe_fintype_card,Fintype.card_coe] using
      (ENat.card_le_card_of_injective (f := (Subtype.val : s → X)) Subtype.val_injective)
  rcases finite_or_infinite X with hfin | hinf
  · let : Fintype X := Fintype.ofFinite X
    apply le_antisymm (iSup_le hle)
    rw [ENat.card_eq_coe_fintype_card,←Finset.card_univ]
    exact le_iSup (fun s : Finset X => (s.card : ℕ∞)) Finset.univ
  · rw [ENat.card_eq_top_of_infinite]
    apply top_unique
    rw [←ENat.iSup_natCast]
    apply iSup_le
    intro n
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq X n
    rw [←hs]
    exact le_iSup (fun t : Finset X => (t.card : ℕ∞)) s

/-- On ANY noncritical analytic fibre, including infinite fibres, every
local analytic multiplicity is one. The existing supremum-of-finite-sums
count therefore equals the actual extended fibre cardinality. -/
theorem fibreMultiplicity_eq_encard_of_noncritical_fibre
    {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hf : AnalyticOnNhd ℂ f U)
    (hd : ∀ z ∈ U ∩ f ⁻¹' {y}, deriv f z ≠ 0) :
    fibreMultiplicity f U y = (U ∩ f ⁻¹' {y}).encard := by
  classical
  have hlocal (z : ↥(U ∩ f ⁻¹' {y})) : localMultiplicity f z = 1 := by
    rw [←ramificationMultiplicity_add_one (hf z z.property.1),
      (ramificationMultiplicity_eq_zero (hf z z.property.1)).mpr (hd z z.property),zero_add]
  have hsum (s : Finset ↥(U ∩ f ⁻¹' {y})) :
      (∑ z ∈ s, localMultiplicity f z) = (s.card : ℕ∞) := by
    simp [hlocal]
  unfold fibreMultiplicity
  simp_rw [hsum]
  exact iSup_finset_card_eq_enat_card ↥(U ∩ f ⁻¹' {y})
end MCWDClassification