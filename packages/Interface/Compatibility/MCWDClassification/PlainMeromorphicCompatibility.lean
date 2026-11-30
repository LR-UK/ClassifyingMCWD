module
public import MCWDClassification.PlainMeromorphicDefinitions
public import MCWDClassification.MeromorphicGlobalBehaviour
public import MCWDClassification.MeromorphicLocalIsometry
public import MCWDClassification.OrbitModes
public import MCWDClassification.SphereConnectivity

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology BigOperators ENNReal

namespace MCWDClassification.Plain

variable (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ}
  (hU : IsWanderingDomain f U)

theorem orbitDistortion_eq (n : ℕ) (z : U) :
    orbitDistortion f U n z =
      (meromorphicMap f hf).wanderingLambda hU n z := by
  unfold orbitDistortion
  rw [dite_eq_left ⟨hf, hU⟩]

theorem orbitRadius_eq (n : ℕ) (z : U) :
    orbitRadius f U n z =
      (meromorphicMap f hf).wanderingDelta hU n z := by
  unfold orbitRadius
  rw [dite_eq_left ⟨hf, hU⟩]

theorem forwardDomain_eq (n : ℕ) :
    forwardDomain f U n =
      ((meromorphicMap f hf).forwardComponent
        ((meromorphicMap f hf).wanderingBasePoint hU) n : Set ℂ) := by
  unfold forwardDomain
  have H : (meromorphicMap f hf).IsWanderingDomain U := hU
  rw [dite_eq_left H.nonempty]
  rfl

theorem orbitDistance_eq (n : ℕ) (z w : U) :
    orbitDistance f U n z w =
      (meromorphicMap f hf).wanderingOrbitDistance hU
        ((meromorphicMap f hf).wanderingBasePoint hU) n z w := by
  rw [orbitDistance, forwardDomain_eq f hf hU]
  let g := meromorphicMap f hf
  let z₀ := g.wanderingBasePoint hU
  have H : g.IsWanderingDomain U := hU
  let F := g.wanderingSystem H H.nonconstant z₀.property
  let x := F.orbit (g.wanderingInitialPoint hU z₀ z) n
  let y := F.orbit (g.wanderingInitialPoint hU z₀ w) n
  change planeHyperbolicDistance (g.forwardComponent z₀ n)
    ((g.representative^[n]) z) ((g.representative^[n]) w) = coverDistance (F.discCover n) x y
  rw [← g.wanderingInitialPoint_orbit_coe hU z₀ z n,
    ← g.wanderingInitialPoint_orbit_coe hU z₀ w n]
  exact planeHyperbolicDistance_eq (g.forwardComponent z₀ n) (F.discCover n) x y


theorem connectivity_eq (n : ℕ) :
    connectivity (forwardDomain f U n) =
      (meromorphicMap f hf).wanderingConnectivity hU n := by
  rw [forwardDomain_eq f hf hU]
  rfl

theorem hasEventualConnectivity_iff (c : ℕ∞) :
    HasEventualConnectivity f U c ↔
      (meromorphicMap f hf).HasEventualConnectivity hU c := by
  simp only [HasEventualConnectivity,
    WanderingDynamics.PlaneMeromorphicMap.HasEventualConnectivity,
    connectivity_eq f hf hU]

theorem globallyContracting_iff :
    IsGloballyContracting f U ↔
      (meromorphicMap f hf).WanderingGloballyContracting hU := by
  simp only [IsGloballyContracting,
    WanderingDynamics.PlaneMeromorphicMap.WanderingGloballyContracting,
    orbitDistance_eq f hf hU]

theorem globallySemiContracting_iff :
    IsGloballySemiContracting f U ↔
      (meromorphicMap f hf).WanderingGloballySemiContracting hU := by
  simp only [IsGloballySemiContracting,
    WanderingDynamics.PlaneMeromorphicMap.WanderingGloballySemiContracting,
    orbitDistance_eq f hf hU]
  rfl

theorem globallyEventuallyIsometric_iff :
    IsGloballyEventuallyIsometric f U ↔
      (meromorphicMap f hf).WanderingGloballyEventuallyIsometric hU := by
  simp only [IsGloballyEventuallyIsometric,
    WanderingDynamics.PlaneMeromorphicMap.WanderingGloballyEventuallyIsometric,
    orbitDistance_eq f hf hU]
  rfl

theorem locallyEventuallyIsometric_iff :
    IsLocallyEventuallyIsometric f U ↔
      (meromorphicMap f hf).WanderingLocallyEventuallyIsometric hU := by
  simp only [IsLocallyEventuallyIsometric,
    WanderingDynamics.PlaneMeromorphicMap.WanderingLocallyEventuallyIsometric,
    orbitDistance_eq f hf hU]
  rfl

theorem infinitesimallyContracting_iff :
    IsInfinitesimallyContracting f U ↔
      (meromorphicMap f hf).WanderingInfinitesimallyContracting hU := by
  simp only [IsInfinitesimallyContracting,
    WanderingDynamics.PlaneMeromorphicMap.WanderingInfinitesimallyContracting,
    orbitDistortion_eq f hf hU]

theorem infinitesimallySemiContracting_iff :
    IsInfinitesimallySemiContracting f U ↔
      (meromorphicMap f hf).WanderingInfinitesimallySemiContracting hU := by
  simp only [IsInfinitesimallySemiContracting,
    WanderingDynamics.PlaneMeromorphicMap.WanderingInfinitesimallySemiContracting,
    orbitDistortion_eq f hf hU]

theorem infinitesimallyEventuallyIsometric_iff :
    IsInfinitesimallyEventuallyIsometric f U ↔
      (meromorphicMap f hf).WanderingInfinitesimallyEventuallyIsometric hU := by
  simp only [IsInfinitesimallyEventuallyIsometric,
    WanderingDynamics.PlaneMeromorphicMap.WanderingInfinitesimallyEventuallyIsometric,
    orbitDistortion_eq f hf hU]

theorem essentiallyThin_iff :
    IsEssentiallyThin f U ↔
      (meromorphicMap f hf).WanderingEssentiallyThin hU := by
  simp only [IsEssentiallyThin,
    WanderingDynamics.PlaneMeromorphicMap.WanderingEssentiallyThin,
    orbitRadius_eq f hf hU]

theorem essentiallyThick_iff :
    IsEssentiallyThick f U ↔
      (meromorphicMap f hf).WanderingEssentiallyThick hU := by
  exact not_congr (essentiallyThin_iff f hf hU)

theorem orbitDistance_model (n : ℕ) (z w : U) :
    orbitDistance f U n z w =
      ((meromorphicMap f hf).wanderingModel hU).orbitDistance n
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) z)
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) w) := by
  rw [orbitDistance_eq f hf hU]
  rfl


theorem orbitDistortion_model (n : ℕ) (z : U) :
    orbitDistortion f U n z =
      ((meromorphicMap f hf).wanderingModel hU).distortion n
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) z) := by
  rw [orbitDistortion_eq f hf hU]
  rfl

theorem orbitRadius_model (n : ℕ) (z : U) :
    orbitRadius f U n z =
      ((meromorphicMap f hf).wanderingModel hU).orbitInjectivityRadius n
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) z) := by
  rw [orbitRadius_eq f hf hU]
  rfl

theorem eventuallyCoincident_model (z w : U) :
    EventuallyCoincident f z w ↔
      ((meromorphicMap f hf).wanderingModel hU).EventuallyCoincident
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) z)
        ((meromorphicMap f hf).wanderingPointEquiv hU
          ((meromorphicMap f hf).wanderingBasePoint hU) w) :=
  (meromorphicMap f hf).wanderingEventuallyCoincident_iff hU z w

theorem bimodal_iff :
    IsBimodal f U ↔ ((meromorphicMap f hf).wanderingModel hU).Bimodal := by
  let F := (meromorphicMap f hf).wanderingModel hU
  let e := (meromorphicMap f hf).wanderingPointEquiv hU
    ((meromorphicMap f hf).wanderingBasePoint hU)
  let contracts (x y : F.U 0) :=
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ∧
      ∀ n, 0 < F.orbitDistance n x y
  let semicontracts (x y : F.U 0) :=
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n x y
  have hall (Q : F.U 0 → F.U 0 → Prop) :
      (∀ x y : U, Q (e x) (e y)) ↔ ∀ x y, Q x y := by
    constructor
    · intro h x y
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      exact h a b
    · intro h x y
      exact h (e x) (e y)
  have hex (Q : F.U 0 → F.U 0 → Prop) :
      (∃ x y : U, Q (e x) (e y)) ↔ ∃ x y, Q x y := by
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨e x, e y, h⟩
    · rintro ⟨x, y, h⟩
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      exact ⟨a, b, h⟩
  simp only [IsBimodal, HyperbolicSystem.Bimodal,
    orbitDistance_model f hf hU]
  exact and_congr (hex contracts) (and_congr (hex semicontracts)
    (hall (fun x y => ¬ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n in atTop, F.orbitDistance n x y = c)))

theorem trimodal_iff :
    IsTrimodal f U ↔ ((meromorphicMap f hf).wanderingModel hU).Trimodal := by
  let F := (meromorphicMap f hf).wanderingModel hU
  let e := (meromorphicMap f hf).wanderingPointEquiv hU
    ((meromorphicMap f hf).wanderingBasePoint hU)
  let contracts (x y : F.U 0) :=
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ∧
      ∀ n, 0 < F.orbitDistance n x y
  let semicontracts (x y : F.U 0) :=
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 c) ∧
      ∀ n, c < F.orbitDistance n x y
  have hex (Q : F.U 0 → F.U 0 → Prop) :
      (∃ x y : U, Q (e x) (e y)) ↔ ∃ x y, Q x y := by
    constructor
    · rintro ⟨x, y, h⟩
      exact ⟨e x, e y, h⟩
    · rintro ⟨x, y, h⟩
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      exact ⟨a, b, h⟩
  let isometric (x y : F.U 0) :=
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c
  simp only [IsTrimodal, HyperbolicSystem.Trimodal,
    orbitDistance_model f hf hU]
  exact and_congr (hex contracts) (and_congr (hex semicontracts) (hex isometric))

end MCWDClassification.Plain
