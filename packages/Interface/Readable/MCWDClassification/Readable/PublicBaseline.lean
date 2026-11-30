module
public import MCWDClassification.PlainMeromorphicCompatibility
public import MCWDClassification.ProperHolomorphicCompactRH
public import MCWDClassification.ProperHolomorphicGlobalConnectivityRH
public import MCWDClassification.ProvedNonproperBolschConnectivity
public import MCWDClassification.EntireWanderingTheoremA
public import MCWDClassification.Theorem15RevisedSemicontracting
public import MCWDClassification.AnnularPlaneDeckCyclicity
public import MCWDClassification.ConditionalFatouConnectivity
public import MCWDClassification.Prop52PublicLogarithmicLimit
public import MCWDClassification.Sections.Section05HarmonicMeasure
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.Sections.Section01Example
public import MCWDClassification.Sections.Section07Model
public import MCWDClassification.Sections.Section06Classification
public import MCWDClassification.Sections.Section01Distortion
public import MCWDClassification.Sections.Section01RadiusPropagation
public import MCWDClassification.Sections.Section04Foliations
public import MCWDClassification.Sections.Section04DynamicalFoliations
public import MCWDClassification.ThinSystemExactAnnuli
public import MCWDClassification.Sections.Section01Absorbing
public import MCWDClassification.Sections.Section01Foliations
public import MCWDClassification.Sections.Section04GrandOrbits
public import MCWDClassification.Sections.Section05Harmonic
public import MCWDClassification.Sections.Section05BoundaryComponents
public import MCWDClassification.Sections.Section05PositiveBoundary
public import MCWDClassification.Sections.Section04DoublyConnected
public import MCWDClassification.Sections.Section04Homomorphisms
public import MCWDClassification.Sections.Section02ContinuousLimits
public import MCWDClassification.Sections.Section04Limits
public import MCWDClassification.EventualClosedSubgroupTopology
public import MCWDClassification.Sections.Section02Realisation
public import MCWDClassification.Sections.Section03
public import MCWDClassification.Sections.Section03RadiusPropagation
public import MCWDClassification.Definitions
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.InjectivityRadius
public import MCWDClassification.SurfaceDistortionLimit
public import MCWDClassification.Sections.Section02Injectivity
public import MCWDClassification.Sections.Section03Distortion
public import MCWDClassification.Sections.Section02Preferred

                                                                                                                                                                           
/-! Internal proved surface interfaces. Source: source/MCWD.pdf. -/
/-! # Internal analytic baseline for the introduction adapters

Only the eight baseline results with active proof callers are retained here.
The current public numbered interfaces are in Solution and StatementSections.
Analytic leaves are construction data, rather than the public topological
competitor class. The pair-dependent eventual-isometry predicate below is a
broader uniqueness-test condition; public existence uses a uniform distance
cutoff. Source: source/MCWD.pdf, with the subsequent uniform-cutoff clarification.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationLegacy
open MCWDClassification AreaDeficit.Surfaces Function Set Filter
open scoped Manifold BigOperators Topology ContDiff ENNReal

local instance (P : Prop) : Decidable P := Classical.propDecidable P

                                                                                   
def IsMeromorphic (f : ℂ → ℂ) : Prop := MeromorphicNFOn f univ

                                                                                   
def IsRationalMeromorphic (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    ∀ a : ℂ, f =ᶠ[𝓝[≠] a] (fun z => p.eval z / q.eval z)

def IsTranscendentalMeromorphic (f : ℂ → ℂ) : Prop :=
  IsMeromorphic f ∧ ¬ IsRationalMeromorphic f

                                                                                
def IsNormalSequenceOn {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (g : ℕ → X → Y) (V : Set X) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k →
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ h : V → Y,
      TendstoLocallyUniformly (fun n (z : V) => g (k (j n)) z) h atTop

def regularSet (f : ℂ → ℂ) : Set ℂ := {z | AnalyticAt ℂ f z}

def validOrbitSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∀ n : ℕ, (f^[n]) z ∈ regularSet f}

                                                                               
def sphericalIterate (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : OnePoint ℂ :=
  ((f^[n]) z : OnePoint ℂ)

def fatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ validOrbitSet f ∧
    IsNormalSequenceOn (sphericalIterate f) V}

def juliaSet (f : ℂ → ℂ) : Set ℂ := (fatouSet f)ᶜ

def fatouComponent (f : ℂ → ℂ) (z : ℂ) : Set ℂ :=
  connectedComponentIn (fatouSet f) z

def IsFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z ∈ fatouSet f, U = fatouComponent f z

def IsWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧ ∀ z ∈ U, ∀ n m : ℕ, n ≠ m →
    fatouComponent f ((f^[n]) z) ≠ fatouComponent f ((f^[m]) z)

def forwardDomain (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ :=
  if h : U.Nonempty then fatouComponent f ((f^[n]) h.choose) else ∅

                                                                       
def meromorphicMap (f : ℂ → ℂ) (hf : IsMeromorphic f) :
    WanderingDynamics.PlaneMeromorphicMap where
  representative := f
  normal := hf

def hyperbolicDistance (U : Set ℂ) (z w : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ h : IsOpen U, ∃ _hz : z ∈ U, ∃ _hw : w ∈ U,
    ∃ p : DiscCover (⟨U, h⟩ : TopologicalSpace.Opens ℂ),
    r = sInf {d : ℝ | ∃ a b : unitDisc,
      (p.projection a : ℂ) = z ∧ (p.projection b : ℂ) = w ∧
      d = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}}

                                                                               
def orbitDistance (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z w : U) : ℝ :=
  hyperbolicDistance (forwardDomain f U n) ((f^[n]) z) ((f^[n]) w)

def orbitLambda (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z : U) : ℝ :=
  if h : IsMeromorphic f ∧ IsWanderingDomain f U then
    (meromorphicMap f h.1).wanderingLambda h.2 n z
  else 0

def orbitRadius (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z : U) : ℝ≥0∞ :=
  if h : IsMeromorphic f ∧ IsWanderingDomain f U then
    (meromorphicMap f h.1).wanderingDelta h.2 n z
  else 0

def EventuallyCoincident (f : ℂ → ℂ) {U : Set ℂ} (z w : U) : Prop :=
  ∃ n : ℕ, (f^[n]) z = (f^[n]) w

def IsGloballyContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0)

def IsGloballySemiContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z w : U, ¬ EventuallyCoincident f z w →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      ∀ n, orbitDistance f U n z w ≠ c

def IsGloballyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ N : ℕ, ∀ z w : U, ¬ EventuallyCoincident f z w →
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, orbitDistance f U n z w = c

def IsLocallyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set U, IsCompact K → ∃ N : ℕ,
    ∀ z ∈ K, ∀ w ∈ K, ¬ EventuallyCoincident f z w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, orbitDistance f U n z w = c

def IsInfinitesimallyContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z : U, Tendsto
    (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - orbitLambda f U n z)) atTop atTop

def IsInfinitesimallySemiContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z : U, Summable (fun n => 1 - orbitLambda f U n z) ∧
    Set.Infinite {n | orbitLambda f U n z < 1}

def IsInfinitesimallyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : U, orbitLambda f U n z = 1

def IsEssentiallyThin (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z : U, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n => orbitRadius f U (k n) z) atTop (𝓝 0)

def IsEssentiallyThick (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ¬ IsEssentiallyThin f U

def sphereComplement (U : Set ℂ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ

def connectivity (U : Set ℂ) : ℕ∞ :=
  ENat.card (ConnectedComponents (sphereComplement U))


def HasEventualConnectivity (f : ℂ → ℂ) (U : Set ℂ) (c : ℕ∞) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, connectivity (forwardDomain f U n) = c

def IsBimodal (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < orbitDistance f U n z w) ) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      (∀ n, c < orbitDistance f U n z w) ) ∧
  (∀ z w : U, ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, orbitDistance f U n z w = c)

def IsTrimodal (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < orbitDistance f U n z w) ) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      ∀ n, c < orbitDistance f U n z w) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, orbitDistance f U n z w = c)


abbrev SingularAnalyticFoliation := MCWDClassification.SingularAnalyticFoliation


abbrev homotopicallyNontrivialSubset {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∃ x ∈ S, ∃ γ : Path x x, range γ ⊆ S ∧ ¬ γ.Homotopic (Path.refl x)

                                                                                 
abbrev contractingAnalyticFoliation (F : MCWDClassification.HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∀ a x y, x ∈ C.leaf a → y ∈ C.leaf a →
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)

abbrev eventuallyIsometricAnalyticFoliation (F : MCWDClassification.HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∃ n₀ : ℕ, ∀ a x, x ∈ C.leaf a → ∀ y, y ∈ C.leaf a → x ≠ y →
    F.orbit x n₀ ≠ F.orbit y n₀ →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, F.orbitDistance n x y = c

abbrev dynamicalAnalyticFoliation (F : MCWDClassification.HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∃ D : (n : ℕ) → SingularAnalyticFoliation (F.U n),
    (∀ a, (D 0).leaf a = C.leaf a) ∧
    ∀ n a, MapsTo (F.map n) ((D n).leaf a) ((D (n + 1)).leaf (F.map n a))


                                                                                         
theorem proposition_1_4 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z₀ : U) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => orbitRadius f U (nk k) z₀)
      atTop (𝓝 0)) :
    ∀ w : U, Tendsto (fun k => orbitRadius f U (nk k) w)
      atTop (𝓝 0) := by
  change Tendsto (fun k => MCWDClassification.Plain.orbitRadius f U (nk k) z₀) atTop (𝓝 0) at hz
  change ∀ w : U, Tendsto (fun k => MCWDClassification.Plain.orbitRadius f U (nk k) w)
        atTop (𝓝 0)
  let g := MCWDClassification.Plain.meromorphicMap f hf
  let F := g.wanderingModel hU
  let e := g.wanderingPointEquiv hU (g.wanderingBasePoint hU)
  have hz' : Tendsto (fun k => F.orbitInjectivityRadius (nk k) (e z₀)) atTop (𝓝 0) := by
    simpa only [MCWDClassification.Plain.orbitRadius_model f hf hU] using hz
  intro w
  have h := MCWDClassification.proposition_3_4 F (e z₀) nk hz' (e w)
  simp only [MCWDClassification.Plain.orbitRadius_model f hf hU]
  exact h

theorem proposition_1_1 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z w : U) :
    (∀ n : ℕ,
      Real.exp (-2 * orbitDistance f U 0 z w) * (1 - orbitLambda f U n w) ≤
        1 - orbitLambda f U n z ∧
      1 - orbitLambda f U n z ≤
        Real.exp (2 * orbitDistance f U 0 z w) * (1 - orbitLambda f U n w)) ∧
    (Summable (fun n => 1 - orbitLambda f U n z) ↔
      Summable (fun n => 1 - orbitLambda f U n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n w)) atTop atTop) ∧
    (Set.Finite {n | 1 - orbitLambda f U n z ≠ 0} ↔
      Set.Finite {n | 1 - orbitLambda f U n w ≠ 0}) := by
  change (∀ n : ℕ,
        Real.exp (-2 * MCWDClassification.Plain.orbitDistance f U 0 z w) * (1 - MCWDClassification.Plain.orbitDistortion f U n w) ≤
          1 - MCWDClassification.Plain.orbitDistortion f U n z ∧
        1 - MCWDClassification.Plain.orbitDistortion f U n z ≤
          Real.exp (2 * MCWDClassification.Plain.orbitDistance f U 0 z w) * (1 - MCWDClassification.Plain.orbitDistortion f U n w)) ∧
      (Summable (fun n => 1 - MCWDClassification.Plain.orbitDistortion f U n z) ↔
        Summable (fun n => 1 - MCWDClassification.Plain.orbitDistortion f U n w)) ∧
      (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - MCWDClassification.Plain.orbitDistortion f U n z)) atTop atTop ↔
        Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - MCWDClassification.Plain.orbitDistortion f U n w)) atTop atTop) ∧
      (Set.Finite {n | 1 - MCWDClassification.Plain.orbitDistortion f U n z ≠ 0} ↔
        Set.Finite {n | 1 - MCWDClassification.Plain.orbitDistortion f U n w ≠ 0})
  let g := MCWDClassification.Plain.meromorphicMap f hf
  let F := g.wanderingModel hU
  let e := g.wanderingPointEquiv hU (g.wanderingBasePoint hU)
  have h := MCWDClassification.proposition_3_3 F (e z) (e w)
  simpa only [MCWDClassification.Plain.orbitDistance_model f hf hU,
    MCWDClassification.Plain.orbitDistortion_model f hf hU] using h



theorem theorem_1_9
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U)
    (hsemi : IsInfinitesimallySemiContracting f U) :
    let F := (meromorphicMap f hf).wanderingModel hU
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    ∃ (C : (n : ℕ) → SingularAnalyticFoliation (F.U n))
      (A : (n : ℕ) → Set (F.U n)) (V : (n : ℕ) → TopologicalSpace.Opens (F.U n)) (n₀ : ℕ),
      (∀ n ≥ n₀,
        homotopicallyNontrivialSubset (A n) ∧ IsCompact (A n) ∧
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
          ((A n) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
        interior (A n) = V n ∧ A n = closure (V n : Set (F.U n)) ∧
        MapsTo (F.map n) (A n) (A (n + 1)) ∧
        ∀ x ∈ A n, deriv ((chartAt ℂ (F.map n x) ∘ F.map n ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (V n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set U, IsCompact K → ∀ᶠ n in atTop, ∀ w ∈ K,
        F.orbit ((meromorphicMap f hf).wanderingPointEquiv hU ((meromorphicMap f hf).wanderingBasePoint hU) w) n ∈ A n) ∧
      dynamicalAnalyticFoliation F (C 0) ∧ contractingAnalyticFoliation F (C 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0),
        contractingAnalyticFoliation F E → ∀ a, E.leaf a = (C 0).leaf a) ∧
      ∀ n a, MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) := by
  change let F := (MCWDClassification.Plain.meromorphicMap f hf).wanderingModel hU
      (∀ w : U, Tendsto (fun n => MCWDClassification.Plain.orbitRadius f U n w) atTop (𝓝 0)) ∧
      ∃ (C : (n : ℕ) → SingularAnalyticFoliation (F.U n))
        (A : (n : ℕ) → Set (F.U n)) (V : (n : ℕ) → TopologicalSpace.Opens (F.U n)) (n₀ : ℕ),
        (∀ n ≥ n₀,
          homotopicallyNontrivialSubset (A n) ∧ IsCompact (A n) ∧
          (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
            ((A n) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
          interior (A n) = V n ∧ A n = closure (V n : Set (F.U n)) ∧
          MapsTo (F.map n) (A n) (A (n + 1)) ∧
          ∀ x ∈ A n, deriv ((chartAt ℂ (F.map n x) ∘ F.map n ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) ≠ 0) ∧
        Tendsto (fun n => conformalAnnulusModulus (V n)) atTop (𝓝 ⊤) ∧
        (∀ K : Set U, IsCompact K → ∀ᶠ n in atTop, ∀ w ∈ K,
          F.orbit ((MCWDClassification.Plain.meromorphicMap f hf).wanderingPointEquiv hU ((MCWDClassification.Plain.meromorphicMap f hf).wanderingBasePoint hU) w) n ∈ A n) ∧
        dynamicalAnalyticFoliation F (C 0) ∧ contractingAnalyticFoliation F (C 0) ∧
        (∀ E : SingularAnalyticFoliation (F.U 0),
          contractingAnalyticFoliation F E → ∀ a, E.leaf a = (C 0).leaf a) ∧
        ∀ n a, MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n))
  have h := MCWDClassification.theorem_1_9 (MCWDClassification.Plain.meromorphicMap f hf) hU
    ((MCWDClassification.Plain.essentiallyThin_iff f hf hU).mp hthin)
    ((MCWDClassification.Plain.infinitesimallySemiContracting_iff f hf hU).mp hsemi)
  simp only [MCWDClassification.Plain.orbitRadius_eq f hf hU]
  exact h

theorem theorem_1_8
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U)
    (hiso : IsInfinitesimallyEventuallyIsometric f U) :
    let F := (meromorphicMap f hf).wanderingModel hU
    (∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n)) ∧
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => conformalAnnulusModulus (F.U n)) atTop (𝓝 ⊤) ∧
    ∃ C L : (n : ℕ) → SingularAnalyticFoliation (F.U n),
      dynamicalAnalyticFoliation F (C 0) ∧ contractingAnalyticFoliation F (C 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0), contractingAnalyticFoliation F E →
        ∀ a, E.leaf a = (C 0).leaf a) ∧
      dynamicalAnalyticFoliation F (L 0) ∧ eventuallyIsometricAnalyticFoliation F (L 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0), eventuallyIsometricAnalyticFoliation F E →
        ∀ a, E.leaf a = (L 0).leaf a) ∧
      ∀ n a,
        MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) ∧
        MapsTo (fun x => F.orbit x n) ((L 0).leaf a) ((L n).leaf (F.orbit a n)) := by
  change let F := (MCWDClassification.Plain.meromorphicMap f hf).wanderingModel hU
      (∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n)) ∧
      (∀ w : U, Tendsto (fun n => MCWDClassification.Plain.orbitRadius f U n w) atTop (𝓝 0)) ∧
      Tendsto (fun n => conformalAnnulusModulus (F.U n)) atTop (𝓝 ⊤) ∧
      ∃ C L : (n : ℕ) → SingularAnalyticFoliation (F.U n),
        dynamicalAnalyticFoliation F (C 0) ∧ contractingAnalyticFoliation F (C 0) ∧
        (∀ E : SingularAnalyticFoliation (F.U 0), contractingAnalyticFoliation F E →
          ∀ a, E.leaf a = (C 0).leaf a) ∧
        dynamicalAnalyticFoliation F (L 0) ∧ eventuallyIsometricAnalyticFoliation F (L 0) ∧
        (∀ E : SingularAnalyticFoliation (F.U 0), eventuallyIsometricAnalyticFoliation F E →
          ∀ a, E.leaf a = (L 0).leaf a) ∧
        ∀ n a,
          MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) ∧
          MapsTo (fun x => F.orbit x n) ((L 0).leaf a) ((L n).leaf (F.orbit a n))
  have h := MCWDClassification.theorem_1_8 (MCWDClassification.Plain.meromorphicMap f hf) hU
    ((MCWDClassification.Plain.essentiallyThin_iff f hf hU).mp hthin)
    ((MCWDClassification.Plain.infinitesimallyEventuallyIsometric_iff f hf hU).mp hiso)
  simp only [MCWDClassification.Plain.orbitRadius_eq f hf hU]
  exact h

theorem theorem_1_6 :
    ∃ f : ℂ → ℂ, IsTranscendentalMeromorphic f ∧
      ∃ U : Set ℂ, IsWanderingDomain f U ∧ IsLocallyEventuallyIsometric f U ∧
        ¬ IsGloballyEventuallyIsometric f U := by
  obtain ⟨g, hg, U, hU, hl, hn⟩ := MCWDClassification.theorem_1_6
  refine ⟨g.representative, ⟨g.normal, hg⟩, U, hU, ?_, ?_⟩
  · exact (MCWDClassification.Plain.locallyEventuallyIsometric_iff g.representative g.normal hU).mpr hl
  · exact mt (MCWDClassification.Plain.globallyEventuallyIsometric_iff g.representative g.normal hU).mp hn

theorem theorem_1_5 (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    (IsGloballyContracting f U ∧
      (HasEventualConnectivity f U 1 ∨ HasEventualConnectivity f U 2 ∨
       HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, HasEventualConnectivity f U c)) ∨
    (IsEssentiallyThick f U ∧ IsGloballySemiContracting f U ∧
      (HasEventualConnectivity f U 1 ∨ HasEventualConnectivity f U 2 ∨
       HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, HasEventualConnectivity f U c)) ∨
    (IsEssentiallyThin f U ∧ IsInfinitesimallySemiContracting f U ∧ IsBimodal f U ∧
      (HasEventualConnectivity f U 2 ∨ HasEventualConnectivity f U ⊤) ∧
      ∀ z : U, Tendsto (fun n => orbitRadius f U n z) atTop (𝓝 0)) ∨
    (IsEssentiallyThick f U ∧ IsGloballyEventuallyIsometric f U ∧
      ∃ c, HasEventualConnectivity f U c) ∨
    (IsEssentiallyThick f U ∧ IsLocallyEventuallyIsometric f U ∧
      ¬ IsGloballyEventuallyIsometric f U ∧ HasEventualConnectivity f U ⊤) ∨
    (IsEssentiallyThin f U ∧ IsInfinitesimallyEventuallyIsometric f U ∧
      IsTrimodal f U ∧ HasEventualConnectivity f U 2 ∧
      ∀ z : U, Tendsto (fun n => orbitRadius f U n z) atTop (𝓝 0)) := by
  change (MCWDClassification.Plain.IsGloballyContracting f U ∧
        (MCWDClassification.Plain.HasEventualConnectivity f U 1 ∨ MCWDClassification.Plain.HasEventualConnectivity f U 2 ∨
         MCWDClassification.Plain.HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, MCWDClassification.Plain.HasEventualConnectivity f U c)) ∨
      (MCWDClassification.Plain.IsEssentiallyThick f U ∧ MCWDClassification.Plain.IsGloballySemiContracting f U ∧
        (MCWDClassification.Plain.HasEventualConnectivity f U 1 ∨ MCWDClassification.Plain.HasEventualConnectivity f U 2 ∨
         MCWDClassification.Plain.HasEventualConnectivity f U ⊤ ∨ ¬ ∃ c, MCWDClassification.Plain.HasEventualConnectivity f U c)) ∨
      (MCWDClassification.Plain.IsEssentiallyThin f U ∧ MCWDClassification.Plain.IsInfinitesimallySemiContracting f U ∧ MCWDClassification.Plain.IsBimodal f U ∧
        (MCWDClassification.Plain.HasEventualConnectivity f U 2 ∨ MCWDClassification.Plain.HasEventualConnectivity f U ⊤) ∧
        ∀ z : U, Tendsto (fun n => MCWDClassification.Plain.orbitRadius f U n z) atTop (𝓝 0)) ∨
      (MCWDClassification.Plain.IsEssentiallyThick f U ∧ MCWDClassification.Plain.IsGloballyEventuallyIsometric f U ∧
        ∃ c, MCWDClassification.Plain.HasEventualConnectivity f U c) ∨
      (MCWDClassification.Plain.IsEssentiallyThick f U ∧ MCWDClassification.Plain.IsLocallyEventuallyIsometric f U ∧
        ¬ MCWDClassification.Plain.IsGloballyEventuallyIsometric f U ∧ MCWDClassification.Plain.HasEventualConnectivity f U ⊤) ∨
      (MCWDClassification.Plain.IsEssentiallyThin f U ∧ MCWDClassification.Plain.IsInfinitesimallyEventuallyIsometric f U ∧
        MCWDClassification.Plain.IsTrimodal f U ∧ MCWDClassification.Plain.HasEventualConnectivity f U 2 ∧
        ∀ z : U, Tendsto (fun n => MCWDClassification.Plain.orbitRadius f U n z) atTop (𝓝 0))
  have h := MCWDClassification.theorem_1_5_with_semicontracting_connectivity_two
    MCWDClassification.nonproper_bolsch_connectivity
    MCWDClassification.annularPlaneDeckCyclicity_proved (MCWDClassification.Plain.meromorphicMap f hf.1) hf.2 hU
  simpa only [← MCWDClassification.Plain.globallyContracting_iff f hf.1 hU,
    ← MCWDClassification.Plain.globallySemiContracting_iff f hf.1 hU,
    ← MCWDClassification.Plain.globallyEventuallyIsometric_iff f hf.1 hU,
    ← MCWDClassification.Plain.locallyEventuallyIsometric_iff f hf.1 hU,
    ← MCWDClassification.Plain.infinitesimallySemiContracting_iff f hf.1 hU,
    ← MCWDClassification.Plain.infinitesimallyEventuallyIsometric_iff f hf.1 hU,
    ← MCWDClassification.Plain.essentiallyThin_iff f hf.1 hU, ← MCWDClassification.Plain.essentiallyThick_iff f hf.1 hU,
    ← MCWDClassification.Plain.hasEventualConnectivity_iff f hf.1 hU, ← MCWDClassification.Plain.bimodal_iff f hf.1 hU,
    ← MCWDClassification.Plain.trimodal_iff f hf.1 hU, ← MCWDClassification.Plain.orbitRadius_eq f hf.1 hU] using h

theorem lemma_6_2
    (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {U : Set ℂ} (hU : IsWanderingDomain f U) :
    (∀ n, connectivity (forwardDomain f U n) = ⊤) ∨
    (∃ k : ℕ, 3 ≤ k ∧ HasEventualConnectivity f U (k : ℕ∞)) ∨
    (∃ N : ℕ, ∀ n ≥ N,
      connectivity (forwardDomain f U n) = 1 ∨ connectivity (forwardDomain f U n) = 2) := by
  change (∀ n, MCWDClassification.Plain.connectivity (MCWDClassification.Plain.forwardDomain f U n) = ⊤) ∨
      (∃ k : ℕ, 3 ≤ k ∧ MCWDClassification.Plain.HasEventualConnectivity f U (k : ℕ∞)) ∨
      (∃ N : ℕ, ∀ n ≥ N,
        MCWDClassification.Plain.connectivity (MCWDClassification.Plain.forwardDomain f U n) = 1 ∨ MCWDClassification.Plain.connectivity (MCWDClassification.Plain.forwardDomain f U n) = 2)
  have h := (MCWDClassification.Plain.meromorphicMap f hf.1).connectivity_trichotomy_of_nonproperBolsch
    MCWDClassification.nonproper_bolsch_connectivity hf.2 hU
  simpa only [← MCWDClassification.Plain.connectivity_eq f hf.1 hU,
    ← MCWDClassification.Plain.hasEventualConnectivity_iff f hf.1 hU] using h

theorem theorem_A
    (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (hent : AnalyticOnNhd ℂ f Set.univ)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (hsc : IsSimplyConnected U) :
    (IsInfinitesimallyContracting f U → IsGloballyContracting f U) ∧
    (IsInfinitesimallySemiContracting f U → IsGloballySemiContracting f U) ∧
    (IsInfinitesimallyEventuallyIsometric f U →
      IsGloballyEventuallyIsometric f U) := by
  change (MCWDClassification.Plain.IsInfinitesimallyContracting f U → MCWDClassification.Plain.IsGloballyContracting f U) ∧
      (MCWDClassification.Plain.IsInfinitesimallySemiContracting f U → MCWDClassification.Plain.IsGloballySemiContracting f U) ∧
      (MCWDClassification.Plain.IsInfinitesimallyEventuallyIsometric f U →
        MCWDClassification.Plain.IsGloballyEventuallyIsometric f U)
  have h := (MCWDClassification.Plain.meromorphicMap f hf).entire_simplyConnected_wandering_theoremA hent hU hsc
  simpa only [← MCWDClassification.Plain.infinitesimallyContracting_iff f hf hU,
    ← MCWDClassification.Plain.globallyContracting_iff f hf hU,
    ← MCWDClassification.Plain.infinitesimallySemiContracting_iff f hf hU,
    ← MCWDClassification.Plain.globallySemiContracting_iff f hf hU,
    ← MCWDClassification.Plain.infinitesimallyEventuallyIsometric_iff f hf hU,
    ← MCWDClassification.Plain.globallyEventuallyIsometric_iff f hf hU] using h

end MCWDClassificationLegacy


