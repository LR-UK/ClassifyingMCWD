module
public import MCWDClassification.MeromorphicWanderingTopology
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.ThickLocalEventualIsometry

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The introduction's local eventual isometry (lines 218–219), with one
threshold for all noncoalescing pairs in each compact subset of the actual domain. -/
def WanderingLocallyEventuallyIsometric (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∀ K : Set U, IsCompact K → ∃ N : ℕ,
    ∀ z ∈ K, ∀ w ∈ K, ¬ f.WanderingEventuallyCoincident z w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N,
        f.wanderingOrbitDistance hU (f.wanderingBasePoint hU) n z w = c

/-- Homeomorphic transport preserves the full compact-uniform statement;
this does not use a pointwise/local equivalence. -/
theorem wanderingLocallyEventuallyIsometric_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingLocallyEventuallyIsometric hU ↔
      (f.wanderingModel hU).LocallyEventuallyIsometric := by
  let H := f.wanderingPointHomeomorph hU (f.wanderingBasePoint hU)
  constructor
  · intro h K hK
    obtain ⟨N, hN⟩ := h (H.symm '' K) (hK.image H.symm.continuous)
    refine ⟨N, fun x hx y hy hne => ?_⟩
    have hne' : ¬ f.WanderingEventuallyCoincident (H.symm x) (H.symm y) := by
      intro he
      have he' := (f.wanderingEventuallyCoincident_iff hU (H.symm x) (H.symm y)).mp he
      change (f.wanderingModel hU).EventuallyCoincident (H (H.symm x)) (H (H.symm y)) at he'
      exact hne ((congrArg₂ ((f.wanderingModel hU).EventuallyCoincident)
        (H.apply_symm_apply x) (H.apply_symm_apply y)).mp he')
    obtain ⟨c, hc, hcn⟩ := hN (H.symm x) ⟨x, hx, rfl⟩ (H.symm y) ⟨y, hy, rfl⟩ hne'
    refine ⟨c, hc, fun n hn => ?_⟩
    have he := hcn n hn
    change (f.wanderingModel hU).orbitDistance n (H (H.symm x)) (H (H.symm y)) = c at he
    exact (congrArg₂ ((f.wanderingModel hU).orbitDistance n)
      (H.apply_symm_apply x) (H.apply_symm_apply y)).symm.trans he
  · intro h K hK
    obtain ⟨N, hN⟩ := h (H '' K) (hK.image H.continuous)
    refine ⟨N, fun z hz w hw hne => ?_⟩
    have hne' : ¬ (f.wanderingModel hU).EventuallyCoincident (H z) (H w) := by
      intro he
      exact hne ((f.wanderingEventuallyCoincident_iff hU z w).mpr he)
    exact hN (H z) ⟨z, hz, rfl⟩ (H w) ⟨w, hw, rfl⟩ hne'

/-- The actual meromorphic thick eventually-isometric branch, using the
paper's checked compact-intersection proof on its concrete component system.
This makes no connectivity claim and is not the full Theorem 1.5. -/
theorem wanderingLocallyEventuallyIsometric_of_thick (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U)
    (hi : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (ht : f.WanderingEssentiallyThick hU) :
    f.WanderingLocallyEventuallyIsometric hU := by
  apply (f.wanderingLocallyEventuallyIsometric_iff hU).mpr
  let z := f.wanderingPointEquiv hU (f.wanderingBasePoint hU) (f.wanderingBasePoint hU)
  obtain ⟨P⟩ := MCWDClassification.nonempty_preferredDiscLift (f.wanderingModel hU) z
  exact P.locallyEventuallyIsometric_of_thick
    ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hi)
    ((f.wanderingEssentiallyThick_iff hU).mp ht)

end WanderingDynamics.PlaneMeromorphicMap
