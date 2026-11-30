module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section
namespace MCWDClassification

/-- Double connectivity for the open hyperbolic surfaces in this project,
expressed by annular topology. The case `r = 0` includes a punctured disc.
This definition uses a homeomorphism, not a deck-group or fundamental-group
condition, and makes no assertion about conformal modulus. -/
def IsDoublyConnected (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
    Nonempty (M ≃ₜ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1})

end MCWDClassification
