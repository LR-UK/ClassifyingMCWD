module
public import MCWDClassification.MeromorphicWanderingSystem
public import MCWDClassification.OrbitBehaviour

@[expose] public section
open Set Function
open scoped ENNReal
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A constant map cannot have a wandering domain: its first two forward
component labels coincide. Thus nonconstancy need not be an extra hypothesis. -/
theorem IsWanderingDomain.nonconstant {f : PlaneMeromorphicMap} {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : ¬ ∃ c, ∀ w, f.representative w = c := by
  rintro ⟨c, hc⟩
  obtain ⟨a, ha, hUa⟩ := hU.1
  have haU : a ∈ U := hUa.symm ▸ mem_connectedComponentIn ha
  apply hU.2 a haU 1 2 (by decide)
  congr 1
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hc]

/-- Identify each point of the given domain with a point of the constructed
system's initial component. Only membership proofs change, not plane values. -/
def wanderingInitialPoint (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ w : U) :
    (f.wanderingSystem hU hU.nonconstant z₀.property).U 0 :=
  ⟨w, by
    change (w : ℂ) ∈ (f.forwardComponent (z₀ : ℂ) 0 : Set ℂ)
    rw [f.forwardComponent_zero_eq hU z₀.property]
    exact w.property⟩

/-- Definition 1.3's radius δ_n(w), using the intrinsic injectivity radius
on the actual forward Fatou component. The base point selects the component
system and its covering data; the orbit point is the meromorphic iterate. -/
def wanderingOrbitInjectivityRadius (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ : U) (n : ℕ) (w : U) : ℝ≥0∞ :=
  (f.wanderingSystem hU hU.nonconstant z₀.property).orbitInjectivityRadius n
    (f.wanderingInitialPoint hU z₀ w)

/-- The transported point has the original meromorphic orbit. -/
theorem wanderingInitialPoint_orbit_coe (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ w : U) (n : ℕ) :
    Subtype.val ((f.wanderingSystem hU hU.nonconstant z₀.property).orbit
      (f.wanderingInitialPoint hU z₀ w) n) = (f.representative^[n]) w :=
  f.wanderingSystem_orbit_coe hU hU.nonconstant z₀.property
    (f.wanderingInitialPoint hU z₀ w) n

end WanderingDynamics.PlaneMeromorphicMap
