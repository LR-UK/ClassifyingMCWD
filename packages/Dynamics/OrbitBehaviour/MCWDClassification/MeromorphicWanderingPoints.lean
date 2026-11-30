module
public import MCWDClassification.MeromorphicWanderingDistortion

@[expose] public section
open Set
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

theorem IsWanderingDomain.nonempty {f : PlaneMeromorphicMap} {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : U.Nonempty := by
  obtain ⟨a, ha, rfl⟩ := hU.1
  exact ⟨a, mem_connectedComponentIn ha⟩

/-- A fixed auxiliary point selects component and covering data; all dynamical
predicates below still quantify over every point of the original domain. -/
def wanderingBasePoint (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : U :=
  ⟨hU.nonempty.choose, hU.nonempty.choose_spec⟩

/-- The previously verified concrete system, with its auxiliary point fixed. -/
def wanderingModel (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : MCWDClassification.HyperbolicSystem :=
  f.wanderingSystem hU hU.nonconstant (f.wanderingBasePoint hU).property

/-- All points of the initial Fatou component occur in the adapter. This
surjectivity is needed when transferring universal or existential quantifiers. -/
def wanderingPointEquiv (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ : U) :
    U ≃ (f.wanderingSystem hU hU.nonconstant z₀.property).U 0 where
  toFun := f.wanderingInitialPoint hU z₀
  invFun w := ⟨Subtype.val w, by
    have hw := w.property
    change Subtype.val w ∈ (f.forwardComponent (z₀ : ℂ) 0 : Set ℂ) at hw
    rw [f.forwardComponent_zero_eq hU z₀.property] at hw
    exact hw⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv w := by apply Subtype.ext; rfl

/-- The canonical model point still has the original meromorphic iterate. -/
theorem wanderingModel_orbit_coe (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (w : U) (n : ℕ) :
    Subtype.val ((f.wanderingModel hU).orbit
      (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) w) n) =
      (f.representative^[n]) w :=
  f.wanderingInitialPoint_orbit_coe hU (f.wanderingBasePoint hU) w n

end WanderingDynamics.PlaneMeromorphicMap
