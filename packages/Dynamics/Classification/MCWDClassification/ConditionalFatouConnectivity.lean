module
public import MCWDClassification.ConditionalBolschConnectivity
public import MCWDClassification.ConnectivitySequences

@[expose] public section
noncomputable section
open Set

namespace WanderingDynamics.PlaneMeromorphicMap

/-- Lemma 6.2 for the actual wandering connectivity sequence, conditional
only on the explicitly named nonproper Bolsch branch. This retains the
transcendental-meromorphic hypothesis and all three source alternatives. -/
theorem connectivity_trichotomy_of_nonproperBolsch
    (f : PlaneMeromorphicMap) (hBolsch : MCWDClassification.NonproperBolschConnectivity)
    (htrans : ¬ FunctionTheory.IsRationalMeromorphic f.representative)
    {U : Set ℂ} (hU : f.IsWanderingDomain U) :
    (∀ n, f.wanderingConnectivity hU n = ⊤) ∨
    (∃ k : ℕ, 3 ≤ k ∧ f.HasEventualConnectivity hU (k : ℕ∞)) ∨
    (∃ N : ℕ, ∀ n ≥ N,
      f.wanderingConnectivity hU n = 1 ∨ f.wanderingConnectivity hU n = 2) := by
  apply MCWDClassification.connectivity_sequence_trichotomy
    (f.wanderingConnectivity hU) (f.one_le_wanderingConnectivity hU)
  intro n hthree
  exact f.forwardComponent_target_connectivity_le_source_of_nonproperBolsch
    hBolsch htrans hU.nonconstant
    (hU.1.subset_fatouSet (f.wanderingBasePoint hU).property) n hthree

end WanderingDynamics.PlaneMeromorphicMap
