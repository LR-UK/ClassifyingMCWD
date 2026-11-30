module
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.Interface.IntrinsicPlaneDistance

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology BigOperators ENNReal

namespace MCWDClassification.Plain

local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Mathlib's normal representative convention fixes the finite values at poles. -/
def IsMeromorphic (f : ℂ → ℂ) : Prop := MeromorphicNFOn f univ

/-- Rationality is equality of meromorphic germs with a quotient of polynomials. -/
def IsRationalMeromorphic (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    ∀ a : ℂ, f =ᶠ[𝓝[≠] a] (fun z => p.eval z / q.eval z)

def IsTranscendentalMeromorphic (f : ℂ → ℂ) : Prop :=
  IsMeromorphic f ∧ ¬ IsRationalMeromorphic f

/-- Every subsequence has a further subsequence converging locally uniformly. -/
def IsNormalSequenceOn {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (g : ℕ → X → Y) (V : Set X) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k →
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ h : V → Y,
      TendstoLocallyUniformly (fun n (z : V) => g (k (j n)) z) h atTop

def regularSet (f : ℂ → ℂ) : Set ℂ := {z | AnalyticAt ℂ f z}

def validOrbitSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∀ n : ℕ, (f^[n]) z ∈ regularSet f}

/-- The sphere is Mathlib's one-point compactification of the complex plane. -/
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

/-- A point of U selects its forward component. For a wandering domain,
the component is independent of this point. -/
def forwardDomain (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ :=
  if h : U.Nonempty then fatouComponent f ((f^[n]) h.choose) else ∅

/-- The adapter supplies the existing proofs with the same function. -/
def meromorphicMap (f : ℂ → ℂ) (hf : IsMeromorphic f) :
    WanderingDynamics.PlaneMeromorphicMap where
  representative := f
  normal := hf

@[simp] theorem meromorphicMap_wandering (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) :
    (meromorphicMap f hf).IsWanderingDomain U ↔ IsWanderingDomain f U := Iff.rfl

/-- Distance of the actual iterates in their forward Fatou component.
The definition uses universal covers directly and has no meromorphic-map adapter. -/
def orbitDistance (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z w : U) : ℝ :=
  planeHyperbolicDistance (forwardDomain f U n) ((f^[n]) z) ((f^[n]) w)

def orbitDistortion (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z : U) : ℝ :=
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
    (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - orbitDistortion f U n z)) atTop atTop

def IsInfinitesimallySemiContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z : U, Summable (fun n => 1 - orbitDistortion f U n z) ∧
    Set.Infinite {n | orbitDistortion f U n z < 1}

def IsInfinitesimallyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : U, orbitDistortion f U n z = 1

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

end MCWDClassification.Plain
