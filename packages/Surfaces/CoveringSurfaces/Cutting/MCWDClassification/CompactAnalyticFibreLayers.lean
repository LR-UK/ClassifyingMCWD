module
public import MCWDClassification.AnalyticPersistentFibreCore
public import MCWDClassification.CompactAnalyticWeightedValence
public import Mathlib.Topology.Semicontinuity.Defs
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Compact analytic closure supplies actual finite fibres on the open source. -/
theorem finite_fibres_of_compact_analytic_closure {f : ℂ → ℂ} {U : Set ℂ}
    (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) :
    ∀ y : ℂ,(U ∩ f ⁻¹' {y}).Finite := by
  obtain ⟨N,hN⟩ := exists_uniform_fibre_encard_bound_on_compact f hK hf hnc
  intro y
  exact Set.finite_of_encard_le_coe ((encard_mono (inter_subset_inter_left _ subset_closure)).trans (hN y))

/-- Weighted analytic valence on an actual compactly contained open source
cannot decrease near a target value, including at critical target values. -/
theorem fibreMultiplicity_eventually_le_of_compact_closure {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) (y : ℂ) :
    ∀ᶠ w in 𝓝 y,fibreMultiplicity f U y ≤ fibreMultiplicity f U w :=
  fibreMultiplicity_eventually_le_of_finite_fibres hU (hf.mono subset_closure)
    (finite_fibres_of_compact_analytic_closure hK hf hnc)
    (fun z hz => hnc z (subset_closure hz)) y

/-- Every finite positive weighted sheet layer is OPEN. Its defining count
retains analytic critical multiplicity, not just the ordinary fibre cardinal. -/
theorem isOpen_fibreMultiplicity_superlevel_of_compact_closure {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) (m : ℕ) :
    IsOpen {y : ℂ | (m : ℕ∞) ≤ fibreMultiplicity f U y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  filter_upwards [fibreMultiplicity_eventually_le_of_compact_closure hU hK hf hnc y] with w hw
  exact hy.trans hw
/-- Lower semicontinuity of the actual analytic multiplicity function. -/
theorem lowerSemicontinuous_fibreMultiplicity_of_compact_closure {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hf : AnalyticOnNhd ℂ f (closure U))
    (hnc : ∀ z ∈ closure U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) :
    LowerSemicontinuous (fibreMultiplicity f U) := by
  intro y a ha
  filter_upwards [fibreMultiplicity_eventually_le_of_compact_closure hU hK hf hnc y] with w hw
  exact ha.trans_le hw
end MCWDClassification

