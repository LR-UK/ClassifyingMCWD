module
public import MCWDClassification.Readable.BehaviorCompatibility
/-! # Plane orbits and distances in the intrinsic wandering-domain model.

Source: source/MCWD.pdf. This proof adapter contains no plane foliation representation.
-/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
namespace MCWDClassificationPalomar.Implementation
open AreaDeficit.Surfaces
variable (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Opens ℂ} (hU : IsWanderingDomain f U)
abbrev g := MCWDClassificationLegacy.meromorphicMap f hf
abbrev H : (g f hf).IsWanderingDomain U := (isWanderingDomain_iff f hf U).mp hU
abbrev F := (g f hf).wanderingModel (H f hf hU)
abbrev V (n : ℕ) := (g f hf).forwardComponent ((g f hf).wanderingBasePoint (H f hf hU)) n

theorem modelOrbit_coe (x : V f hf hU 0) (n : ℕ) :
    ((show V f hf hU n from (F f hf hU).orbit x n) : ℂ) = (f^[n]) x :=
  (g f hf).wanderingSystem_orbit_coe (H f hf hU) (H f hf hU).nonconstant
    ((g f hf).wanderingBasePoint (H f hf hU)).property x n

theorem modelDistance_eq (x y : V f hf hU 0) (n : ℕ) :
    orbitDistance f U n x y = (F f hf hU).orbitDistance n x y := by
  change hyperbolicDistance (forwardDomainOpens f U n) ((f^[n]) x) ((f^[n]) y) =
    MCWDClassification.coverDistance ((F f hf hU).discCover n)
      ((F f hf hU).orbit x n) ((F f hf hU).orbit y n)
  rw [forwardDomain_opens_eq f hf hU n]
  rw [←modelOrbit_coe f hf hU x n,←modelOrbit_coe f hf hU y n]
  exact hyperbolicDistance_eq ((F f hf hU).discCover n) _ _

end MCWDClassificationPalomar.Implementation
