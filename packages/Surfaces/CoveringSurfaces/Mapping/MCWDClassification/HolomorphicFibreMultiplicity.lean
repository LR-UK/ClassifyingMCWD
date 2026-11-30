module
public import MCWDClassification.HolomorphicRamification
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

@[expose] public section
open Set Function Filter
open scoped BigOperators Topology
noncomputable section
namespace MCWDClassification

/-- A fibre counted with its analytic multiplicities. The supremum of
finite partial sums retains infinite fibres and infinite local order.
Constancy of this count on a target is a separate analytic assertion. -/
def fibreMultiplicity (f : ℂ → ℂ) (U : Set ℂ) (y : ℂ) : ℕ∞ :=
  ⨆ s : Finset ↥(U ∩ f ⁻¹' {y}), ∑ z ∈ s, localMultiplicity f z

/-- Every finite selection contributes no more than the full fibre. -/
theorem sum_localMultiplicity_le_fibreMultiplicity {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (s : Finset ↥(U ∩ f ⁻¹' {y})) :
    (∑ z ∈ s, localMultiplicity f z) ≤ fibreMultiplicity f U y :=
  le_iSup (fun t : Finset ↥(U ∩ f ⁻¹' {y}) => ∑ z ∈ t, localMultiplicity f z) s

theorem localMultiplicity_le_fibreMultiplicity {f : ℂ → ℂ} {U : Set ℂ}
    {z y : ℂ} (hz : z ∈ U) (hzy : f z = y) :
    localMultiplicity f z ≤ fibreMultiplicity f U y := by
  classical
  simpa only [Finset.sum_singleton] using
    sum_localMultiplicity_le_fibreMultiplicity
      ({⟨z, hz, hzy⟩} : Finset ↥(U ∩ f ⁻¹' {y}))

/-- When a fibre is empty its analytic count really is zero. -/
theorem fibreMultiplicity_eq_zero_of_empty {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (he : U ∩ f ⁻¹' {y} = ∅) : fibreMultiplicity f U y = 0 := by
  classical
  unfold fibreMultiplicity
  apply le_antisymm _ bot_le
  apply iSup_le
  intro s
  have hs : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzempty : z.val ∈ (∅ : Set ℂ) := by
      rw [← he]
      exact z.property
    exact Set.notMem_empty z.val hzempty
  simp [hs]

/-- A positive count cannot come from an empty fibre. -/
theorem fibre_nonempty_of_fibreMultiplicity_ne_zero {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (h : fibreMultiplicity f U y ≠ 0) : (U ∩ f ⁻¹' {y}).Nonempty := by
  by_contra he
  exact h (fibreMultiplicity_eq_zero_of_empty (Set.not_nonempty_iff_eq_empty.mp he))

/-- Two distinct points of an analytic fibre each contribute at least
one, so a fibre of analytic count at most one is a singleton or empty. -/
theorem fibre_subsingleton_of_fibreMultiplicity_le_one {f : ℂ → ℂ} {U : Set ℂ}
    {y : ℂ} (hf : AnalyticOnNhd ℂ f U) (hc : fibreMultiplicity f U y ≤ 1) :
    (U ∩ f ⁻¹' {y}).Subsingleton := by
  classical
  intro z hz w hw
  by_contra hne
  let a : ↥(U ∩ f ⁻¹' {y}) := ⟨z, hz⟩
  let b : ↥(U ∩ f ⁻¹' {y}) := ⟨w, hw⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  have hsum : localMultiplicity f z + localMultiplicity f w ≤ fibreMultiplicity f U y := by
    simpa only [Finset.sum_pair hab] using
      sum_localMultiplicity_le_fibreMultiplicity ({a, b} : Finset ↥(U ∩ f ⁻¹' {y}))
  have htwo : (2 : ℕ∞) ≤ 1 := by
    calc
      (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ localMultiplicity f z + localMultiplicity f w :=
        add_le_add (Order.one_le_iff_pos.mpr (localMultiplicity_pos (hf z hz.1)))
          (Order.one_le_iff_pos.mpr (localMultiplicity_pos (hf w hw.1)))
      _ ≤ 1 := hsum.trans hc
  norm_num at htwo

/-- Analytic degree one gives exactly one point in the ordinary fibre. -/
theorem fibre_encard_eq_one_of_fibreMultiplicity_eq_one {f : ℂ → ℂ} {U : Set ℂ}
    {y : ℂ} (hf : AnalyticOnNhd ℂ f U) (hc : fibreMultiplicity f U y = 1) :
    (U ∩ f ⁻¹' {y}).encard = 1 := by
  apply le_antisymm
  · exact Set.encard_le_one_iff_subsingleton.mpr
      (fibre_subsingleton_of_fibreMultiplicity_le_one hf hc.le)
  · exact Set.one_le_encard_iff_nonempty.mpr
      (fibre_nonempty_of_fibreMultiplicity_ne_zero (hc.trans_ne one_ne_zero))

/-- For a finite fibre the extended count is its actual finite sum; this
will connect the retained-infinity definition to finite degree formulas. -/
theorem fibreMultiplicity_eq_sum_of_finite {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hfin : (U ∩ f ⁻¹' {y}).Finite) :
    fibreMultiplicity f U y = ∑ z ∈ hfin.toFinset, localMultiplicity f z := by
  classical
  let := hfin.fintype
  have he : (∑ z : ↥(U ∩ f ⁻¹' {y}), localMultiplicity f z) =
      ∑ z ∈ hfin.toFinset, localMultiplicity f z := by
    exact (Finset.sum_subtype hfin.toFinset (fun _ => Set.mem_toFinset)
      (localMultiplicity f)).symm
  rw [← he]
  apply le_antisymm
  · apply iSup_le
    intro s
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  · exact sum_localMultiplicity_le_fibreMultiplicity Finset.univ

/-- A finite fibre whose local germs are nonconstant has finite analytic
count. Infinite local order is excluded explicitly, rather than discarded
by a conversion to natural numbers. -/
theorem fibreMultiplicity_ne_top_of_finite {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hfin : (U ∩ f ⁻¹' {y}).Finite)
    (hnc : ∀ z ∈ U ∩ f ⁻¹' {y}, ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    fibreMultiplicity f U y ≠ ⊤ := by
  classical
  rw [fibreMultiplicity_eq_sum_of_finite hfin]
  exact ENat.sum_ne_top.mpr (fun z hz =>
    localMultiplicity_ne_top_of_not_locally_constant (hnc z (hfin.mem_toFinset.mp hz)))

/-- On a regular finite fibre every local degree is one, so weighted and
ordinary fibre cardinalities agree. -/
theorem fibreMultiplicity_eq_encard_of_deriv_ne_zero {f : ℂ → ℂ} {U : Set ℂ} {y : ℂ}
    (hfin : (U ∩ f ⁻¹' {y}).Finite) (hf : AnalyticOnNhd ℂ f U)
    (hd : ∀ z ∈ U ∩ f ⁻¹' {y}, deriv f z ≠ 0) :
    fibreMultiplicity f U y = (U ∩ f ⁻¹' {y}).encard := by
  classical
  rw [fibreMultiplicity_eq_sum_of_finite hfin]
  calc
    (∑ z ∈ hfin.toFinset, localMultiplicity f z) = ∑ _z ∈ hfin.toFinset, (1 : ℕ∞) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := hfin.mem_toFinset.mp hz
      rw [← ramificationMultiplicity_add_one (hf z hz'.1),
        (ramificationMultiplicity_eq_zero (hf z hz'.1)).mpr (hd z hz'), zero_add]
    _ = (hfin.toFinset.card : ℕ∞) := by simp
    _ = (U ∩ f ⁻¹' {y}).encard :=
      (Set.encard_coe_eq_coe_finsetCard hfin.toFinset).symm.trans
        (congrArg Set.encard hfin.coe_toFinset)

end MCWDClassification
