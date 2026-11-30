module
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Set.Finite.Basic
@[expose] public section
open Set Function
namespace MCWDClassification
/-- Intrinsic target-frontier finiteness descends to ANY actual subcarrier.
The existing continuous-preimage frontier inclusion and injective subtype
inclusion suffice; no clopen, component, Jordan or boundary equality premise
is needed. Apply with C an actual Jordan component and K the whole frontier. -/
theorem finite_intrinsic_frontier_of_subset
    {X : Type*} [TopologicalSpace X] {C K Ω : Set X} (hCK : C ⊆ K)
    (hfinite : (frontier ((Subtype.val : K → X) ⁻¹' Ω)).Finite) :
    (frontier ((Subtype.val : C → X) ⁻¹' Ω)).Finite := by
  have hmap : MapsTo (inclusion hCK) (frontier ((Subtype.val : C → X) ⁻¹' Ω))
      (frontier ((Subtype.val : K → X) ⁻¹' Ω)) :=
    (continuous_inclusion hCK).frontier_preimage_subset ((Subtype.val : K → X) ⁻¹' Ω)
  exact Set.Finite.of_injOn hmap (inclusion_injective hCK).injOn hfinite
end MCWDClassification
