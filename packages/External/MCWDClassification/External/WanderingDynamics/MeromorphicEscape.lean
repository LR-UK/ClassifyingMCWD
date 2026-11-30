module
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics

@[expose] public section

open Set Filter Function
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Forward transport through a family of sets controls all iterates. -/
theorem mapsTo_iterate_of_mapsTo_family
    {E : Type*} (f : E → E) (K : ℕ → Set E)
    (hmap : ∀ n, MapsTo f (K n) (K (n + 1))) (n i : ℕ) :
    MapsTo (f^[i]) (K n) (K (n + i)) := by
  induction i with
  | zero => simpa only [Nat.add_zero, Function.iterate_zero, id_eq] using (mapsTo_id (K n))
  | succ i ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    simpa only [Nat.add_assoc] using hmap (n + i) (ih hz)

namespace PlaneMeromorphicMap

/-- A forward family of regular sets escaping uniformly to infinity has
valid escaping orbits. Its interiors are Fatou points by direct normality. -/
theorem escaping_family
    (f : PlaneMeromorphicMap) (K : ℕ → Set ℂ)
    (hreg : ∀ n, K n ⊆ f.regularSet)
    (hmap : ∀ n, MapsTo f.representative (K n) (K (n + 1)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K n, R < ‖z‖) :
    ∀ n, K n ⊆ f.escapingSet ∧
      ComplexDynamics.EscapesUniformlyOn f.representative (K n) ∧
      interior (K n) ⊆ f.fatouSet := by
  intro n
  have hiter := mapsTo_iterate_of_mapsTo_family f.representative K hmap n
  have hvalid : K n ⊆ f.validOrbitSet := fun z hz i => hreg (n + i) (hiter i hz)
  have huniform : ComplexDynamics.EscapesUniformlyOn f.representative (K n) := by
    intro R
    have H : ∀ᶠ i in atTop, ∀ z ∈ K (n + i), R < ‖z‖ := by
      simpa only [Nat.add_comm n] using
        (tendsto_add_atTop_nat n).eventually (hescape R)
    filter_upwards [H] with i hi
    exact fun z hz => hi _ (hiter i hz)
  refine ⟨fun z hz => ⟨hvalid hz, huniform.subset_escapingSet hz⟩, huniform, ?_⟩
  intro z hz
  exact ⟨interior (K n), isOpen_interior, hz,
    interior_subset.trans hvalid,
    (huniform.mono interior_subset).isNormalSequenceOn⟩

end PlaneMeromorphicMap
end WanderingDynamics
