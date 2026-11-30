module
public import MCWDClassification.External.WanderingDynamics.InvariantCompacts

@[expose] public section

open Set

namespace WanderingDynamics

set_option autoImplicit false

/-- The paper's boundary-invariance assumption supplies the compact system
required by the preimage addendum. -/
def InvariantCompacts.frontiers
    (Φ : MarkedHolomorphicSystem)
    (hfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1)))) : InvariantCompacts Φ where
  compactSet n := frontier (Φ.compactSet n)
  isCompact n := (Φ.isCompact n).of_isClosed_subset isClosed_frontier
    (Φ.isCompact n).isClosed.frontier_subset
  subset_model n := (Φ.isCompact n).isClosed.frontier_subset
  maps_compact n z hz := by
    have H := hfront n hz
    rw [Φ.eval_apply n z (Φ.compact_subset_domain n
      ((Φ.isCompact n).isClosed.frontier_subset hz))] at H
    exact H

end WanderingDynamics
