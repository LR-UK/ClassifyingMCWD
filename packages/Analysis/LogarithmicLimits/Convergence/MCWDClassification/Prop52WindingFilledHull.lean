module
public import MCWDClassification.Prop52WindingStabilityReuse
public import TauCeti.Topology.FilledHull

@[expose] public section
open Set Function Metric unitInterval
noncomputable section
namespace MCWDClassification

/-- Nonzero winding forces the marked point into the actual filled hull.
This reuses Riemann Dynamics' constancy and bounded winding-region theorems
and Tau Ceti's literal connected-complement definition of filled hull. -/
theorem prop52_mem_filledHull_of_winding_ne_zero
    (γ : C(I,ℂ)) (hcl : γ 0 = γ 1) (q : ℂ)
    (hq : q ∉ Set.range γ) (hn : RiemannDynamics.windingNumber γ q ≠ 0) :
    q ∈ TauCeti.filledHull (Set.range γ) := by
  rw [TauCeti.mem_filledHull_iff]
  apply (RiemannDynamics.isBounded_windingRegion hcl).subset
  intro w hw
  have hwc : w ∉ Set.range γ := connectedComponentIn_subset (Set.range γ)ᶜ q hw
  refine ⟨hwc,?_⟩
  have he := RiemannDynamics.windingNumber_eq_of_preconnected hcl
    (isPreconnected_connectedComponentIn (F := (Set.range γ)ᶜ) (x := q))
    (fun t ht => (connectedComponentIn_subset (Set.range γ)ᶜ q ht) (mem_range_self t))
    (mem_connectedComponentIn hq) hw
  exact fun h => hn (he.trans h)
end MCWDClassification
