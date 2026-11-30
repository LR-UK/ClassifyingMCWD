module
public import MCWDClassification.MeromorphicWanderingPoints

@[expose] public section
open Set
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The point correspondence is the identity on plane values, hence a
homeomorphism. This preserves the compact-set quantifier at source lines 218–219. -/
def wanderingPointHomeomorph (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z₀ : U) :
    U ≃ₜ (f.wanderingSystem hU hU.nonconstant z₀.property).U 0 where
  toEquiv := f.wanderingPointEquiv hU z₀
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The exceptional set of pairs is expressed using actual meromorphic
iterates, as in Theorem A and the introduction's global/local terminology. -/
def WanderingEventuallyCoincident (f : PlaneMeromorphicMap) {U : Set ℂ}
    (z w : U) : Prop := ∃ n : ℕ, (f.representative^[n]) z = (f.representative^[n]) w

/-- The adapter preserves the exceptional-pair condition in both directions. -/
theorem wanderingEventuallyCoincident_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (z w : U) :
    f.WanderingEventuallyCoincident z w ↔
      (f.wanderingModel hU).EventuallyCoincident
        (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z)
        (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) w) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    simpa only [f.wanderingModel_orbit_coe] using hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have he := congrArg Subtype.val hn
    simpa only [f.wanderingModel_orbit_coe] using he

end WanderingDynamics.PlaneMeromorphicMap
