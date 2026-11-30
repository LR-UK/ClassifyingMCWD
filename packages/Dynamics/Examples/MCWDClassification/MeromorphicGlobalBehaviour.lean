module
public import MCWDClassification.MeromorphicWanderingTopology
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.SimplyConnectedGlobalIsometry

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Theorem A(i), expressed on the original wandering domain. -/
def WanderingGloballyContracting (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∀ z w : U, Tendsto
    (fun n => f.wanderingOrbitDistance hU (f.wanderingBasePoint hU) n z w) atTop (𝓝 0)

/-- Theorem A(ii), including the exceptional pairs and strict inequality at every time. -/
def WanderingGloballySemiContracting (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∀ z w : U, ¬ f.WanderingEventuallyCoincident z w →
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n => f.wanderingOrbitDistance hU (f.wanderingBasePoint hU) n z w) atTop (𝓝 c) ∧
      ∀ n, f.wanderingOrbitDistance hU (f.wanderingBasePoint hU) n z w ≠ c

/-- Theorem A(iii): the time threshold precedes the quantifier over pairs. -/
def WanderingGloballyEventuallyIsometric (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∃ N : ℕ, ∀ z w : U, ¬ f.WanderingEventuallyCoincident z w →
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N,
      f.wanderingOrbitDistance hU (f.wanderingBasePoint hU) n z w = c

theorem wanderingGloballyContracting_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingGloballyContracting hU ↔ (f.wanderingModel hU).GloballyContracting := by
  let E := f.wanderingPointEquiv hU (f.wanderingBasePoint hU)
  constructor
  · intro h x y
    obtain ⟨z, rfl⟩ := E.surjective x
    obtain ⟨w, rfl⟩ := E.surjective y
    exact h z w
  · intro h z w
    exact h (E z) (E w)

theorem wanderingGloballySemiContracting_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingGloballySemiContracting hU ↔ (f.wanderingModel hU).GloballySemiContracting := by
  let E := f.wanderingPointEquiv hU (f.wanderingBasePoint hU)
  constructor
  · intro h x y hne
    obtain ⟨z, rfl⟩ := E.surjective x
    obtain ⟨w, rfl⟩ := E.surjective y
    exact h z w (fun he => hne ((f.wanderingEventuallyCoincident_iff hU z w).mp he))
  · intro h z w hne
    exact h (E z) (E w)
      (fun he => hne ((f.wanderingEventuallyCoincident_iff hU z w).mpr he))

theorem wanderingGloballyEventuallyIsometric_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingGloballyEventuallyIsometric hU ↔
      (f.wanderingModel hU).GloballyEventuallyIsometric := by
  let E := f.wanderingPointEquiv hU (f.wanderingBasePoint hU)
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, fun x y hne => ?_⟩
    obtain ⟨z, rfl⟩ := E.surjective x
    obtain ⟨w, rfl⟩ := E.surjective y
    exact h z w (fun he => hne ((f.wanderingEventuallyCoincident_iff hU z w).mp he))
  · rintro ⟨N, h⟩
    exact ⟨N, fun z w hne => h (E z) (E w)
      (fun he => hne ((f.wanderingEventuallyCoincident_iff hU z w).mpr he))⟩

/-- Theorem A(i)'s implication holds for any meromorphic wandering domain. -/
theorem wanderingGloballyContracting_of_infinitesimallyContracting
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (h : f.WanderingInfinitesimallyContracting hU) : f.WanderingGloballyContracting hU :=
  (f.wanderingGloballyContracting_iff hU).mpr
    ((f.wanderingModel hU).globallyContracting_of_infinitesimallyContracting
      ((f.wanderingInfinitesimallyContracting_iff hU).mp h))

/-- The semi-contracting branch transferred to the actual wandering domain. -/
theorem wanderingGloballySemiContracting_of_thick
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (h : f.WanderingInfinitesimallySemiContracting hU)
    (ht : f.WanderingEssentiallyThick hU) : f.WanderingGloballySemiContracting hU :=
  (f.wanderingGloballySemiContracting_iff hU).mpr
    ((f.wanderingModel hU).globallySemiContracting_of_thick
      ((f.wanderingInfinitesimallySemiContracting_iff hU).mp h)
      ((f.wanderingEssentiallyThick_iff hU).mp ht))

/-- The meromorphic version with the forward-connectivity hypothesis explicit.
The original entire-function Theorem A still requires deriving this hypothesis
from simple connectivity of the initial domain. -/
theorem wanderingGloballyEventuallyIsometric_of_eventually_simplyConnected
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (h : f.WanderingInfinitesimallyEventuallyIsometric hU)
    (hsc : ∀ᶠ n in atTop,
      SimplyConnectedSpace (f.forwardComponent (f.wanderingBasePoint hU : ℂ) n)) :
    f.WanderingGloballyEventuallyIsometric hU := by
  apply (f.wanderingGloballyEventuallyIsometric_iff hU).mpr
  let z := f.wanderingPointEquiv hU (f.wanderingBasePoint hU) (f.wanderingBasePoint hU)
  obtain ⟨P⟩ := MCWDClassification.nonempty_preferredDiscLift (f.wanderingModel hU) z
  exact P.globallyEventuallyIsometric_of_eventually_simplyConnected
    ((f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp h) hsc

end WanderingDynamics.PlaneMeromorphicMap
