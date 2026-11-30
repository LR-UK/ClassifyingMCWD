module
public import MCWDClassification.External.WanderingDynamics.MeromorphicEscape

@[expose] public section

open Set Function

namespace WanderingDynamics.PlaneMeromorphicMap

set_option autoImplicit false

/-- The manuscript's wandering compact sets: compactness, valid forward
orbits, pairwise disjoint iterate images, and Julia boundary. -/
def IsWanderingCompact (f : PlaneMeromorphicMap) (K : Set ℂ) : Prop :=
  IsCompact K ∧ K ⊆ f.validOrbitSet ∧
    Pairwise (fun i j : ℕ =>
      Disjoint ((f.representative^[i]) '' K) ((f.representative^[j]) '' K)) ∧
    frontier K ⊆ f.juliaSet

/-- A disjoint forward family with valid orbits and Julia boundaries
consists of wandering compact sets. -/
theorem isWanderingCompact_of_forward_family
    (f : PlaneMeromorphicMap) (K : ℕ → Set ℂ)
    (hcompact : ∀ n, IsCompact (K n))
    (hvalid : ∀ n, K n ⊆ f.validOrbitSet)
    (hmap : ∀ n, MapsTo f.representative (K n) (K (n + 1)))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hfront : ∀ n, frontier (K n) ⊆ f.juliaSet) :
    ∀ n, f.IsWanderingCompact (K n) := by
  intro n
  refine ⟨hcompact n, hvalid n, ?_, hfront n⟩
  intro i j hij
  apply (hdis (show n + i ≠ n + j from fun h => hij (Nat.add_left_cancel h))).mono
  · exact (mapsTo_iterate_of_mapsTo_family f.representative K hmap n i).image_subset
  · exact (mapsTo_iterate_of_mapsTo_family f.representative K hmap n j).image_subset

end WanderingDynamics.PlaneMeromorphicMap
