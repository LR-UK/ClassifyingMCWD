module
public import MCWDClassification.MeromorphicWanderingPoints

@[expose] public section
open Set Filter
open scoped Topology BigOperators ENNReal
noncomputable section
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The sequence in (1.2), on points of the original wandering domain. -/
def wanderingLambda (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (n : ℕ) (z : U) : ℝ :=
  f.wanderingDistortion hU (f.wanderingBasePoint hU) n z

/-- The extended injectivity-radius sequence in Definition 1.3. -/
def wanderingDelta (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) (n : ℕ) (z : U) : ℝ≥0∞ :=
  f.wanderingOrbitInjectivityRadius hU (f.wanderingBasePoint hU) n z

/-- Definition 1.2(i), manuscript lines 157–164: divergence of the
nonnegative distortion-defect series, at every original domain point. -/
def WanderingInfinitesimallyContracting (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∀ z : U, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - f.wanderingLambda hU n z))
    atTop atTop

/-- Definition 1.2(ii), including infinitely many strict defects. -/
def WanderingInfinitesimallySemiContracting (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∀ z : U, Summable (fun n => 1 - f.wanderingLambda hU n z) ∧
    Set.Infinite {n | f.wanderingLambda hU n z < 1}

/-- Definition 1.2(iii): one time threshold works for every point. -/
def WanderingInfinitesimallyEventuallyIsometric (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : U, f.wanderingLambda hU n z = 1

/-- Definition 1.3, manuscript lines 196–198: a strictly increasing
subsequence of orbit radii tends to zero at some original domain point. -/
def WanderingEssentiallyThin (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop :=
  ∃ z : U, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n => f.wanderingDelta hU (k n) z) atTop (𝓝 0)

/-- The complementary alternative in Definition 1.3. -/
def WanderingEssentiallyThick (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) : Prop := ¬ f.WanderingEssentiallyThin hU

/-- Transport preserves all points, not just the auxiliary base point. -/
theorem wanderingInfinitesimallyContracting_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingInfinitesimallyContracting hU ↔ (f.wanderingModel hU).InfinitesimallyContracting := by
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := (f.wanderingPointEquiv hU (f.wanderingBasePoint hU)).surjective w
    exact h z
  · intro h z
    exact h (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z)

theorem wanderingInfinitesimallySemiContracting_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingInfinitesimallySemiContracting hU ↔ (f.wanderingModel hU).InfinitesimallySemiContracting := by
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := (f.wanderingPointEquiv hU (f.wanderingBasePoint hU)).surjective w
    exact h z
  · intro h z
    exact h (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z)

theorem wanderingInfinitesimallyEventuallyIsometric_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingInfinitesimallyEventuallyIsometric hU ↔ (f.wanderingModel hU).InfinitesimallyEventuallyIsometric := by
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, fun n hn w => ?_⟩
    obtain ⟨z, rfl⟩ := (f.wanderingPointEquiv hU (f.wanderingBasePoint hU)).surjective w
    exact h n hn z
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn z => h n hn (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z)⟩

theorem wanderingEssentiallyThin_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingEssentiallyThin hU ↔ (f.wanderingModel hU).EssentiallyThin := by
  constructor
  · rintro ⟨z, k, hk, ht⟩
    exact ⟨f.wanderingPointEquiv hU (f.wanderingBasePoint hU) z, k, hk, ht⟩
  · rintro ⟨w, k, hk, ht⟩
    obtain ⟨z, rfl⟩ := (f.wanderingPointEquiv hU (f.wanderingBasePoint hU)).surjective w
    exact ⟨z, k, hk, ht⟩

theorem wanderingEssentiallyThick_iff (f : PlaneMeromorphicMap) {U : Set ℂ}
    (hU : f.IsWanderingDomain U) :
    f.WanderingEssentiallyThick hU ↔ (f.wanderingModel hU).EssentiallyThick :=
  not_congr (f.wanderingEssentiallyThin_iff hU)

end WanderingDynamics.PlaneMeromorphicMap
