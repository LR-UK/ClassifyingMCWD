module
public import MCWDClassification.HolomorphicFibreMultiplicity
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
open Set Function Filter
open scoped BigOperators Topology
noncomputable section
namespace MCWDClassification

/-- Convert a finite analytic fibre to the natural-valued zero count used
by Tau Ceti's local mapping theorem. No infinite order is discarded here:
this identity only applies `toNat` to individual summands. -/
theorem finsum_zero_orders_eq_fibre_sum {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : (U ∩ f ⁻¹' {y}).Finite) :
    (∑ᶠ z ∈ U, analyticOrderNatAt (fun w => f w - y) z) =
      ∑ z ∈ hfin.toFinset, (localMultiplicity f z).toNat := by
  classical
  have hsupport : U ∩ support (fun z => analyticOrderNatAt (fun w => f w - y) z) ⊆
      (hfin.toFinset : Set ℂ) := by
    rintro z ⟨hzU, hzsupport⟩
    apply hfin.mem_toFinset.mpr
    refine ⟨hzU, ?_⟩
    by_contra hne
    apply hzsupport
    have hzero : analyticOrderAt (fun w => f w - y) z = 0 :=
      ((hf z hzU).sub analyticAt_const).analyticOrderAt_eq_zero.mpr
        (sub_ne_zero.mpr hne)
    simp only [analyticOrderNatAt, hzero, ENat.toNat_zero]
  have hsub : (hfin.toFinset : Set ℂ) ⊆ U := fun z hz => (hfin.mem_toFinset.mp hz).1
  rw [finsum_mem_eq_sum_of_subset _ hsupport hsub]
  apply Finset.sum_congr rfl
  intro z hz
  have hzy : f z = y := (hfin.mem_toFinset.mp hz).2
  simp only [analyticOrderNatAt, localMultiplicity]
  rw [hzy]

/-- The same zero count as a finite sum over the actual set of preimages;
this form permits Mathlib's disjoint-union decomposition. -/
theorem finsum_zero_orders_eq_finsum_fibre {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : (U ∩ f ⁻¹' {y}).Finite) :
    (∑ᶠ z ∈ U, analyticOrderNatAt (fun w => f w - y) z) =
      ∑ᶠ z ∈ U ∩ f ⁻¹' {y}, (localMultiplicity f z).toNat := by
  rw [finsum_zero_orders_eq_fibre_sum hf hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin]

/-- When all fibre germs are nonconstant, the total extended count is
finite, so its `toNat` agrees with Tau Ceti's complete zero count. -/
theorem fibreMultiplicity_toNat_eq_finsum_zero_orders {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hfin : (U ∩ f ⁻¹' {y}).Finite)
    (hnc : ∀ z ∈ U ∩ f ⁻¹' {y}, ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    (fibreMultiplicity f U y).toNat =
      ∑ᶠ z ∈ U, analyticOrderNatAt (fun w => f w - y) z := by
  classical
  rw [fibreMultiplicity_eq_sum_of_finite hfin, finsum_zero_orders_eq_fibre_sum hf hfin]
  exact ENat.toNat_sum (fun z hz =>
    localMultiplicity_ne_top_of_not_locally_constant (hnc z (hfin.mem_toFinset.mp hz)))

/-- The central weighted count as a sum over the finite fibre subtype.
The finite subtype uses the Fintype supplied by its finiteness proof. -/
theorem fibreMultiplicity_toNat_eq_sum_subtype {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hfin : (U ∩ f ⁻¹' {y}).Finite)
    (hnc : ∀ z ∈ U ∩ f ⁻¹' {y}, ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    let := hfin.fintype
    (fibreMultiplicity f U y).toNat =
      ∑ z : ↥(U ∩ f ⁻¹' {y}), (localMultiplicity f z).toNat := by
  classical
  let := hfin.fintype
  rw [fibreMultiplicity_eq_sum_of_finite hfin,
    ENat.toNat_sum (fun z hz =>
      localMultiplicity_ne_top_of_not_locally_constant (hnc z (hfin.mem_toFinset.mp hz)))]
  exact Finset.sum_subtype hfin.toFinset (fun _ => Set.mem_toFinset)
    (fun z => (localMultiplicity f z).toNat)

end MCWDClassification
