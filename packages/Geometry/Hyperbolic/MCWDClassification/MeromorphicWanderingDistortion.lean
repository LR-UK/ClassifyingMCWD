module
public import MCWDClassification.MeromorphicWanderingGeometry

@[expose] public section
open Set
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Hyperbolic distance between actual meromorphic orbits in their forward
Fatou component, through the verified intrinsic system interface. -/
def wanderingOrbitDistance (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ : U) (n : ℕ) (z w : U) : ℝ :=
  (f.wanderingSystem hU hU.nonconstant z₀.property).orbitDistance n
    (f.wanderingInitialPoint hU z₀ z) (f.wanderingInitialPoint hU z₀ w)

/-- The hyperbolic distortion λ_n(w) of the actual meromorphic restriction
at its nth iterate. The shared system interface has the intrinsic
metric-derivative compatibility proved in SurfaceDistortionLimit. -/
def wanderingDistortion (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ : U) (n : ℕ) (w : U) : ℝ :=
  (f.wanderingSystem hU hU.nonconstant z₀.property).distortion n
    (f.wanderingInitialPoint hU z₀ w)

end WanderingDynamics.PlaneMeromorphicMap
