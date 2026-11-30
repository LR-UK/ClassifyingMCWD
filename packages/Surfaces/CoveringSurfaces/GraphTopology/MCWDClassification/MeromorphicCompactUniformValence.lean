module
public import MCWDClassification.CompactAnalyticWeightedValence
public import MCWDClassification.MeromorphicOpenMapping
public import MCWDClassification.MeromorphicRadialCutArea

@[expose] public section
noncomputable section
open Set
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A nonconstant meromorphic map has uniformly bounded ordinary fibres on
an actual compact subset of its regular set, simultaneously for every target. -/
theorem exists_uniform_valence_compact_regular
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ f.regularSet) :
    ∃ N : ℕ, ∀ y : ℂ, (K ∩ f.representative ⁻¹' {y}).Finite ∧
      (K ∩ f.representative ⁻¹' {y}).ncard ≤ N := by
  obtain ⟨N,hN⟩ := MCWDClassification.exists_uniform_fibre_encard_bound_on_compact
    f.representative hK (f.analyticOnNhd_regularSet.mono hKr)
    (fun a _ => f.not_eventually_const hn a)
  exact ⟨N,fun y => Set.encard_le_coe_iff_finite_ncard_le.mp (hN y)⟩

/-- Actual compact regular source data supplies one finite bound on weighted
analytic valence for all source subsets and all target values. This is the
finite maximal-sheet prerequisite, without any properness assumption. -/
theorem exists_uniform_weighted_valence_compact_regular
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {K : Set ℂ} (hK : IsCompact K) (hKr : K ⊆ f.regularSet) :
    ∃ N : ℕ, ∀ S : Set ℂ, S ⊆ K → ∀ y : ℂ,
      MCWDClassification.fibreMultiplicity f.representative S y ≤ (N : ℕ∞) :=
  MCWDClassification.exists_uniform_fibreMultiplicity_bound_on_compact
    f.representative hK (f.analyticOnNhd_regularSet.mono hKr)
    (fun a _ => f.not_eventually_const hn a)

end WanderingDynamics.PlaneMeromorphicMap
