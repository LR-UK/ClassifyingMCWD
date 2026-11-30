module
public import MCWDClassification.External.WanderingDynamics.PreimageTailClosure
public import FunctionTheory.Topology.FiniteOrbitCongruence

@[expose] public section

open Set

namespace WanderingDynamics

set_option autoImplicit false

/-- Changing representatives outside their actual domains does not lose any
valid preimages. The symmetric statement follows by swapping the maps. -/
theorem finitePreimageOnDomains_mono_of_eqOn
    {Φ : MarkedHolomorphicSystem} (T : InfiniteTriangle Φ)
    (g f : ℕ → ℂ → ℂ)
    (hgf : ∀ m, EqOn (g m) (f m) (T.neighborhood m).carrier)
    (n j : ℕ) (P : Set ℂ) :
    finitePreimageOnDomains T g n j P ⊆ finitePreimageOnDomains T f n j P := by
  rintro z ⟨hvalid, hP⟩
  have H := FunctionTheory.finiteComposition_eq_of_eqOn_along_orbit
    (fun k => g (n + k)) (fun k => f (n + k))
    (fun k => (T.neighborhood (n + k)).carrier) (j - n) z hvalid
    (fun k _ => hgf (n + k))
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [← H k hk.le]
    exact hvalid k hk
  · rwa [← H (j - n) le_rfl]

end WanderingDynamics
