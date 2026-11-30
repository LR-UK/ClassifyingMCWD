module
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Classifying multiply connected wandering domains — introduction

Source: source/MCWD.pdf.
This is the Palomar statement: the six numbered results in the introduction,
followed by the quoted Theorem A. All non-Mathlib definitions needed here are
displayed below, before use. No proof-library or project-data module is imported.

Statements from the subsequent sections are retained in StatementSections/.
Their proofs, and proofs of the results below, remain in Solution.lean.
The disc metric has curvature −1. The orbit predicates are intended for wandering
Fatou components of meromorphic functions; their definitions do not impose
unnecessary domain hypotheses. Hover over a definition for its meaning.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators

/-! ## Section 1 — Introduction -/

/-- A holomorphic, surjective covering of U by the unit disc.
The map p is an ordinary function ℂ → ℂ; its values outside the disc are irrelevant.
Openness is part of the property, rather than bundled into the domain. -/
def IsPlaneDiscCover (U : Set ℂ) (p : ℂ → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ p (Metric.ball 0 1) ∧
    ∃ hp : MapsTo p (Metric.ball 0 1) U,
      IsCoveringMap (fun a : Metric.ball (0 : ℂ) 1 =>
        (⟨p a, hp a.property⟩ : U)) ∧
      Surjective (fun a : Metric.ball (0 : ℂ) 1 =>
        (⟨p a, hp a.property⟩ : U))

/-- Curvature −1 hyperbolic distance on an open hyperbolic plane domain U.
The infimum uses the explicit disc formula and all pairs of lifts under its
holomorphic disc coverings. The value is 0 if no such covering exists (in
particular if U is not open), or if z or w lies outside U.
The disc formula is d_𝔻(a,b) = 2 arsinh (|a − b| / √((1 − |a|²)(1 − |b|²))).
-/
def hyperbolicDistance (U : Set ℂ) (z w : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ p : ℂ → ℂ, IsPlaneDiscCover U p ∧
    r = sInf {d : ℝ | ∃ a b : Metric.ball (0 : ℂ) 1,
      p a = z ∧ p b = w ∧
      d = 2 * Real.arsinh
        (‖(a : ℂ) - b‖ / Real.sqrt ((1-‖(a : ℂ)‖^2) * (1-‖(b : ℂ)‖^2)))}}

/-- Curvature −1 hyperbolic density on an open hyperbolic plane domain U,
transported from the unit disc by holomorphic coverings. The value is 0 if no
such covering exists (in particular if U is not open), or if z lies outside U. -/
def hyperbolicDensity (U : Set ℂ) (z : ℂ) : ℝ :=
  sInf {r : ℝ | ∃ p : ℂ → ℂ, IsPlaneDiscCover U p ∧
    ∃ a : Metric.ball (0 : ℂ) 1, p a = z ∧
      r = (2 / (1-‖(a : ℂ)‖^2)) / ‖deriv p a‖}

/-- For a meromorphic function f, its Fatou set: points with a neighbourhood on which all
forward iterates are holomorphic and their spherical values have compact-open relatively
compact closure. -/
def fatouSet (f : ℂ → ℂ) : Set ℂ :=
  {z | ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
    (∀ w ∈ V, ∀ n : ℕ, AnalyticAt ℂ f (f^[n] w)) ∧
    IsCompact (closure {g : C(V, OnePoint ℂ) |
      ∃ n : ℕ, ∀ w : V, g w = (f^[n] w : OnePoint ℂ)})}

/-- For a meromorphic function f and z in its Fatou set, the Fatou component containing z. -/
def fatouComponent (f : ℂ → ℂ) (z : ℂ) : Set ℂ :=
  connectedComponentIn (fatouSet f) z

/-- For a meromorphic function f, this says that U is one of its Fatou components. -/
def IsFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z ∈ fatouSet f, U = fatouComponent f z

/-- For a meromorphic function f, this says that U is a wandering Fatou component: its
forward Fatou components are pairwise distinct. -/
def IsWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  IsFatouComponent f U ∧ ∀ z ∈ U, ∀ n m : ℕ, n ≠ m →
    fatouComponent f (f^[n] z) ≠ fatouComponent f (f^[m] z)

/-- The forward domains of a wandering Fatou component U of f.
Time zero is U itself; at positive times take the forward Fatou component,
without choosing a representative point of U. -/
def forwardDomain (f : ℂ → ℂ) (U : Set ℂ) : ℕ → Set ℂ
  | 0 => U
  | n+1 => ⋃ z ∈ U, fatouComponent f (f^[n+1] z)

/-- Mathlib meromorphic normal-form convention on the whole plane. Functions have type ℂ →
ℂ, with the finite values at poles fixed by that convention. -/
def IsMeromorphic (f : ℂ → ℂ) : Prop := MeromorphicNFOn f univ

/-- For a wandering Fatou component U of a meromorphic function f, and z ∈ U, this is the
hyperbolic derivative norm of f at fⁿ(z), from the n-th forward domain to the next. -/
def orbitLambda (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  hyperbolicDensity (forwardDomain f U (n+1)) (f^[n+1] z) *
    ‖deriv f (f^[n] z)‖ /
    hyperbolicDensity (forwardDomain f U n) (f^[n] z)

/- Paper 1.1; source/MCWD.pdf.
Let f:ℂ→ℂ̂ be a meromorphic function with a wandering domain U. Then, for any z, w∈ U and all n≥ 0,

e^(-2d_U(z,w)) (1 - λₙ(w)) ≤ 1 - λₙ(z) ≤
e^(2d_U(z,w))(1 - λₙ(w)).

In particular, whether the series

∑ₙ₌₀^∞ (1 - λₙ(z))

converges, diverges, or has a finite number of non-zero terms does not depend on the choice of z∈ U.
-/
theorem proposition_1_1 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z w : U) :
    (∀ n : ℕ,
      Real.exp (-2 * hyperbolicDistance U z w) * (1 - orbitLambda f U n w) ≤
        1 - orbitLambda f U n z ∧
      1 - orbitLambda f U n z ≤
        Real.exp (2 * hyperbolicDistance U z w) * (1 - orbitLambda f U n w)) ∧
    (Summable (fun n => 1 - orbitLambda f U n z) ↔
      Summable (fun n => 1 - orbitLambda f U n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - orbitLambda f U n w)) atTop atTop) ∧
    (Set.Finite {n | (1 - orbitLambda f U n z) ≠ 0} ↔
      Set.Finite {n | (1 - orbitLambda f U n w) ≠ 0}) := by
  sorry

/- Paper 1.2; source/MCWD.pdf.
Let f:ℂ→ℂ̂ be a meromorphic function with a wandering domain U.

    (i) If ∑ₙ₌₀^∞(1 - λₙ(z)) = +∞ for all z∈ U, we say that U is infinitesimally contracting.
    (ii) If ∑ₙ₌₀^∞(1 - λₙ(z)) < +∞ and λₙ(z) < 1 for infinitely many values of n for every z∈ U,
we say that U is infinitesimally semi-contracting.
    (iii) If there exists N≥ 0 such that λₙ(z) = 1 for all n≥ N and every z∈ U, we say that U is
infinitesimally eventually isometric.
-/
/-- For a wandering Fatou component U of a meromorphic function f, this expresses
infinitesimal contraction: at every point, the accumulated distortion deficits 1 − λₙ
tend to +∞. -/
def IsInfinitesimallyContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z : U, Tendsto
    (fun N : ℕ => ∑ n ∈ Finset.range N, (1 - orbitLambda f U n z)) atTop atTop

/-- For a wandering Fatou component U of a meromorphic function f, this expresses
infinitesimal semi-contraction: at every point the distortion deficits are summable,
with λₙ < 1 infinitely often. -/
def IsInfinitesimallySemiContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z : U, Summable (fun n => 1 - orbitLambda f U n z) ∧
    Set.Infinite {n | orbitLambda f U n z < 1}

/-- For a wandering Fatou component U of a meromorphic function f, this expresses
infinitesimal eventual isometry: after one common time, λₙ = 1 at every point. -/
def IsInfinitesimallyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ z : U, orbitLambda f U n z = 1

/- Paper 1.3; source/MCWD.pdf.
Let f be a meromorphic function with a wandering domain U. For z∈ U and n≥ 0, let δₙ(z) denote the
injectivity radius of Uₙ at fⁿ(z) (see Definition 2.10). We say that U is essentially thin if
there exists z₀∈ U and an increasing sequence (nₖ)ₖ₌₀^∞ such that δ_(n_k)(z₀)→ 0 as k→ +∞. A
wandering domain that is not essentially thin is said to be essentially thick.
-/
/-- For a path in an open hyperbolic plane domain U, its extended hyperbolic length: the
supremum of finite ordered distance sums. -/
def planePathLength {U : Set ℂ} {x y : U} (γ : Path x y) : ℝ≥0∞ :=
  ⨆ q : ℕ × {a : ℕ → unitInterval // Monotone a},
    ∑ i ∈ Finset.range q.1,
      ENNReal.ofReal (hyperbolicDistance U
        (γ (q.2.val (i+1))) (γ (q.2.val i)))

/-- For an open hyperbolic plane domain U and z ∈ U, half the infimum of lengths of
non-null-homotopic loops based at z; ∞ if no such loop exists. -/
def planeInjectivityRadius (U : Set ℂ) (z : ℂ) : ℝ≥0∞ :=
  sInf {r | ∃ x : U, (x : ℂ) = z ∧ ∃ γ : Path x x,
    ¬ γ.Homotopic (Path.refl x) ∧ r = planePathLength γ / 2}

/-- For a wandering Fatou component U of a meromorphic function f, and z ∈ U, this is the
injectivity radius of the n-th forward domain at fⁿ(z). -/
def orbitRadius (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  planeInjectivityRadius (forwardDomain f U n) (f^[n] z)

/-- For a wandering Fatou component U of a meromorphic function f, this expresses essential
thinness: some orbit has a subsequence of injectivity radii tending to zero. -/
def IsEssentiallyThin (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z : U, ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n => orbitRadius f U (k n) z) atTop (𝓝 0)

/-- For a wandering Fatou component U of a meromorphic function f, this expresses essential
thickness: U is not essentially thin. -/
def IsEssentiallyThick (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ¬ IsEssentiallyThin f U

/- Paper 1.4; source/MCWD.pdf.
Let f be a meromorphic function with a wandering domain U, and let z₀∈ U. If (nₖ)ₖ₌₀^∞ is a
sequence such that δ_(n_k)(z₀)→ 0, then δ_(n_k)(z)→ 0 for all z∈ U.
-/
theorem proposition_1_4 (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (U : Set ℂ) (hU : IsWanderingDomain f U) (z₀ : U) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => orbitRadius f U (nk k) z₀)
      atTop (𝓝 0)) :
    ∀ w : U, Tendsto (fun k => orbitRadius f U (nk k) w)
      atTop (𝓝 0) := by
  sorry

/-- For a wandering Fatou component U of a meromorphic function f, and z,w ∈ U, this is
their orbit distance: the hyperbolic distance between fⁿ(z) and fⁿ(w) in the n-th
forward domain. -/
def orbitDistance (f : ℂ → ℂ) (U : Set ℂ) (n : ℕ) (z w : ℂ) : ℝ :=
  hyperbolicDistance (forwardDomain f U n) (f^[n] z) (f^[n] w)

/-- The meromorphic germs of f agree with a quotient of two complex polynomials, with
nonzero denominator polynomial. -/
def IsRationalMeromorphic (f : ℂ → ℂ) : Prop :=
  ∃ p q : Polynomial ℂ, q ≠ 0 ∧
    ∀ a : ℂ, f =ᶠ[𝓝[≠] a] (fun z => p.eval z / q.eval z)

/-- A meromorphic normal-form function on the plane that is not rational. -/
def IsTranscendentalMeromorphic (f : ℂ → ℂ) : Prop :=
  IsMeromorphic f ∧ ¬ IsRationalMeromorphic f

/-- For a wandering Fatou component U of a meromorphic function f, this means that z and w
coalesce: their forward iterates agree at some time. -/
def EventuallyCoincident (f : ℂ → ℂ) {U : Set ℂ} (z w : U) : Prop :=
  ∃ n : ℕ, f^[n] z = f^[n] w

/-- For a wandering Fatou component U of a meromorphic function f, this expresses global
contraction: every pair of points has orbit distance tending to zero. -/
def IsGloballyContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0)

/-- For a wandering Fatou component U of a meromorphic function f, this expresses global
semi-contraction: every pair that never coalesces has a positive limiting orbit
distance, never attained at finite time. -/
def IsGloballySemiContracting (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ z w : U, ¬ EventuallyCoincident f z w →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      ∀ n, orbitDistance f U n z w ≠ c

/-- For a wandering Fatou component U of a meromorphic function f, this expresses global
eventual isometry: one common time works for all pairs that never coalesce, after which
each pair has positive constant orbit distance. -/
def IsGloballyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ N : ℕ, ∀ z w : U, ¬ EventuallyCoincident f z w →
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, orbitDistance f U n z w = c

/-- For a wandering Fatou component U of a meromorphic function f, this expresses local
eventual isometry: on each compact subset one common time works for all pairs that never
coalesce, after which each pair has positive constant orbit distance. -/
def IsLocallyEventuallyIsometric (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ K : Set U, IsCompact K → ∃ N : ℕ,
    ∀ z ∈ K, ∀ w ∈ K, ¬ EventuallyCoincident f z w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, orbitDistance f U n z w = c

/-- The complement of U in the one-point compactification of the complex plane. -/
def sphereComplement (U : Set ℂ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' U)ᶜ

/-- The number of connected components of the spherical complement of U, with ∞ for an
infinite number. -/
def connectivity (U : Set ℂ) : ℕ∞ :=
  ENat.card (ConnectedComponents (sphereComplement U))

/-- For a wandering Fatou component U of a meromorphic function f, this means that the
connectivity of the forward Fatou components is eventually the constant c. -/
def HasEventualConnectivity (f : ℂ → ℂ) (U : Set ℂ) (c : ℕ∞) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, connectivity (forwardDomain f U n) = c

/-- For a wandering Fatou component U of a meromorphic f, being bimodal means that
both nontrivial contraction to zero and strict convergence to a positive limit occur.
No pair has an eventually constant positive distance. Nontrivial contraction requires
positive distance at every time. Together with eventual coincidence, the three distance
modes exhaust all pairs; this is proved separately. -/
def IsBimodal (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < orbitDistance f U n z w) ) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      (∀ n, c < orbitDistance f U n z w) ) ∧
  (∀ z w : U, ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, orbitDistance f U n z w = c)

/-- For a wandering Fatou component U of a meromorphic f, being trimodal means that
all three distance modes occur: positive distances tending to zero, distances strictly
approaching a positive limit, and an eventually constant positive distance. No separate
noncoincidence condition is needed. Together with eventual coincidence, these modes
exhaust all pairs; this is proved separately. -/
def IsTrimodal (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∃ z w : U, Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0) ∧
    (∀ n, 0 < orbitDistance f U n z w) ) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 c) ∧
      ∀ n, c < orbitDistance f U n z w) ∧
  (∃ z w : U, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n in atTop, orbitDistance f U n z w = c)


/- Paper 1.5; source/MCWD.pdf.
Let U be a wandering domain of a transcendental meromorphic function. Then
   one of the following holds.

    (1)
     U is globally contracting.
    U has eventual connectivity 1, 2, ∞, or
       none.

   (2) U is essentially thick and globally semi-contracting.  U has eventual connectivity 1, 2, ∞,
or
       none.
    (3)  U is essentially thin, infinitesimally semi-contracting, and bimodal. U has eventual
connectivity 2 or ∞ and δₙ(z)→ 0 for all z∈ U.
    (4) U is essentially thick and globally eventually isometric. U has finite or infinite
eventual connectivity.
    (5) U is essentially thick and locally, but not globally, eventually isometric. U has eventual
connectivity ∞.
    (6) U is essentially thin, infinitesimally eventually isometric and trimodal. U has eventual
connectivity 2 and δₙ(z)→ 0 for all z∈ U.
-/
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
  sorry

/- Paper 1.6; source/MCWD.pdf.
There exists a transcendental meromorphic function g with a wandering domain that is locally
eventually isometric but not globally eventually isometric.
-/
theorem theorem_1_6 :
    ∃ f : ℂ → ℂ, IsTranscendentalMeromorphic f ∧
      ∃ U : Set ℂ, IsWanderingDomain f U ∧ IsLocallyEventuallyIsometric f U ∧
        ¬ IsGloballyEventuallyIsometric f U := by
  sorry

/- Paper 1.7 and singular-foliation preliminaries; source/MCWD.pdf.
Let U be a wandering Fatou component of the meromorphic function f.
A contracting foliation has orbit distances tending to zero on every leaf.
The Lean eventually-isometric condition uses one common cutoff n₀: pairs on a
leaf whose images at n₀ differ have constant positive distance for every n ≥ n₀.
This agrees with Definition 1.7 of the current supplied PDF. Public Theorem 1.8
has uniform existence and compares uniform-cutoff competitors for uniqueness.
The internal proof also treats pair-dependent competitors; this additional
supporting scope is not a discrepancy with the current manuscript.
See docs/STATEMENT_NOTES.md.
A foliation ℱ₀ is dynamical if one family (ℱₙ)ₙ≥₀ on the forward components
begins with ℱ₀ and f maps leaves of ℱₙ into leaves of ℱₙ₊₁.
Singular foliations have pointed pronged topological charts. Harmonicity is
separate; uniqueness does not require competitors to be harmonic or dynamical.
-/
/-- The centred open square used for the regular local foliation model. -/
def foliationModelSquare : Set ℂ := {z | |z.re| < 1 ∧ |z.im| < 1}

/-- The m-pronged model domain: the power-map preimage of the squaring
image of the regular square. Local foliation charts use m > 0. -/
def prongedModelDomain (m : ℕ) : Set ℂ :=
  {z | ∃ a ∈ foliationModelSquare, a ^ 2 = z ^ m}

/-- The model leaf through z is a path component of the power-map pullback
of an image horizontal leaf. The singular point and its incident arms belong
to one leaf; m = 2 gives the ordinary regular model. -/
def prongedModelLeaf (m : ℕ) (z : ℂ) : Set ℂ :=
  pathComponentIn {w | ∃ a ∈ foliationModelSquare, ∃ b ∈ foliationModelSquare,
    a ^ 2 = z ^ m ∧ b ^ 2 = w ^ m ∧ a.im = b.im} z

/-- A singular foliation is a partition into path-connected leaves with
pointed pronged local charts. Local plaques are path components of leaf
intersections with a chart; a leaf may re-enter the chart. No harmonicity
is required. Intended here for Riemann surfaces and wandering Fatou components. -/
structure SingularFoliation (X : Type*) [TopologicalSpace X] where
  leaf : X → Set X
  point_mem : ∀ x, x ∈ leaf x
  path_connected : ∀ x, IsPathConnected (leaf x)
  leaf_eq : ∀ x y, y ∈ leaf x → leaf x = leaf y
  local_model : ∀ x, ∃ m : ℕ, 0 < m ∧
    ∃ e : OpenPartialHomeomorph X ℂ,
      x ∈ e.source ∧ e x = 0 ∧ e.target = prongedModelDomain m ∧
      ∀ y ∈ e.source,
        e '' pathComponentIn (leaf y ∩ e.source) y = prongedModelLeaf m (e y)

/-- The leaf through z, viewed as a subset of the ambient complex plane.
For z outside U this set is empty. On U it is exactly the intrinsic leaf,
with no choice of a representative or chart. -/
def SingularFoliation.leafSet {U : Set ℂ} (C : SingularFoliation U) (z : ℂ) : Set ℂ :=
  {w | ∃ hz : z ∈ U, ∃ hw : w ∈ U, (⟨w, hw⟩ : U) ∈ C.leaf ⟨z, hz⟩}

/-- For a singular foliation of an open plane domain, harmonicity means that one
pronged-chart neighbourhood at each point also has a real harmonic function
whose level-set path components are exactly the local leaves. The function is
required to be harmonic only on that neighbourhood, not on the whole domain.
Chart compatibility excludes a constant local potential, so no separate
nonconstancy field is imposed. -/
def planeHarmonicFoliation {U : Set ℂ} (C : SingularFoliation U) : Prop :=
  ∀ x, ∃ (m : ℕ) (e : OpenPartialHomeomorph U ℂ) (u : ℂ → ℝ),
    0 < m ∧ x ∈ e.source ∧ e x = 0 ∧ e.target = prongedModelDomain m ∧
    (∀ y ∈ e.source,
      e '' pathComponentIn (C.leaf y ∩ e.source) y = prongedModelLeaf m (e y)) ∧
    InnerProductSpace.HarmonicOnNhd u (Subtype.val '' e.source) ∧
    ∀ y ∈ e.source, pathComponentIn (C.leaf y ∩ e.source) y =
      pathComponentIn ({w : U | u w = u y} ∩ e.source) y

/-- For a wandering Fatou component U, distances between points on the
same leaf tend to zero under iteration of f. Leaves are ambient plane sets. -/
def planeContractingFoliation (f : ℂ → ℂ) (U : Set ℂ)
    (C : SingularFoliation U) : Prop :=
  ∀ z ∈ U, ∀ w ∈ C.leafSet z,
    Tendsto (fun n => orbitDistance f U n z w) atTop (𝓝 0)

/-- One common cutoff n₀ applies to all leaves and all pairs. Pairs still
distinct at n₀ have positive distance constant for every n ≥ n₀.
This is the common-cutoff condition in Definition 1.7 of the current supplied PDF.
Intended for a wandering Fatou component U of f. -/
def planeEventuallyIsometricFoliation (f : ℂ → ℂ) (U : Set ℂ)
    (C : SingularFoliation U) : Prop :=
  ∃ n₀ : ℕ, ∀ z ∈ U, ∀ w ∈ C.leafSet z,
    f^[n₀] z ≠ f^[n₀] w →
      ∃ c : ℝ, 0 < c ∧ ∀ n ≥ n₀, orbitDistance f U n z w = c

/-- A foliation on a wandering Fatou component U is dynamical if it starts
a family on all forward components and f maps each leaf into the next leaf.
Different source leaves may merge. -/
def planeDynamicalFoliation (f : ℂ → ℂ) (U : Set ℂ)
    (C : SingularFoliation U) : Prop :=
  ∃ D : (n : ℕ) → SingularFoliation (forwardDomain f U n),
    D 0 = C ∧ ∀ n a, f '' (D n).leafSet a ⊆ (D (n+1)).leafSet (f a)

/-- A surface is doubly connected if it is homeomorphic to the punctured plane ℂ ∖ {0}. -/
def IsDoublyConnected (M : Type*) [TopologicalSpace M] : Prop :=
  Nonempty (M ≃ₜ {w : ℂ | w ≠ 0})

/-- The punctured complex plane ℂ ∖ {0}. -/
def puncturedPlane : Set ℂ := ({0} : Set ℂ)ᶜ

/-- The round annulus r < |z| < 1. At r = 0 this is the punctured unit disc. -/
def roundAnnulus (r : ℝ) : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}

/-- U and V are open plane sets related by mutually inverse holomorphic maps.
Both maps are ordinary functions ℂ → ℂ; only their restrictions to U and V matter. -/
def BiholomorphicTo (U V : Set ℂ) : Prop :=
  IsOpen U ∧ IsOpen V ∧ ∃ p q : ℂ → ℂ,
    MapsTo p U V ∧ MapsTo q V U ∧
    DifferentiableOn ℂ p U ∧ DifferentiableOn ℂ q V ∧
    (∀ z ∈ U, q (p z) = z) ∧ ∀ w ∈ V, p (q w) = w

/-- Conformal modulus of a plane set, as the supremum of its conformal model values.
Punctured planes and punctured discs give ∞; a round annulus r < |z| < 1
gives log(1/r)/(2π). The value is 0 if there is no such model, in particular
when the set is not open or is not doubly connected. -/
def annulusModulus (U : Set ℂ) : ℝ≥0∞ :=
  sSup {m : ℝ≥0∞ |
    (m = ⊤ ∧ (BiholomorphicTo U puncturedPlane ∨ BiholomorphicTo U (roundAnnulus 0))) ∨
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ BiholomorphicTo U (roundAnnulus r) ∧
      m = ENNReal.ofReal (Real.log (1/r) / (2*Real.pi))}

/- Paper 1.8; source/MCWD.pdf.
Let f be a meromorphic function, and let U be an essentially thin infinitesimally eventually
isometric wandering domain of f. Then U has eventual connectivity 2 and δₙ(z)→ 0 for all z∈ U; in
particular, Mod Uₙ→ ∞ as n→∞. Furthermore, U admits a unique contracting singular foliation and a
unique eventually isometric singular foliation. Both foliations are dynamical and harmonic.
-/
theorem theorem_1_8
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hiso : IsInfinitesimallyEventuallyIsometric f U) :
    HasEventualConnectivity f U 2 ∧
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => annulusModulus (forwardDomain f U n)) atTop (𝓝 ⊤) ∧
    ∃ C L : SingularFoliation U,
      planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, planeContractingFoliation f U E →
        E = C) ∧
      planeDynamicalFoliation f U L ∧ planeHarmonicFoliation L ∧
      planeEventuallyIsometricFoliation f U L ∧
      (∀ E : SingularFoliation U, planeEventuallyIsometricFoliation f U E →
        E = L) := by
  sorry

/-- A contains a closed loop that is not null-homotopic in the ambient
plane domain U. This specifies the ambient space explicitly. -/
def homotopicallyNontrivialIn (A : Set ℂ) (U : Set ℂ) : Prop :=
  ∃ x : U, (x : ℂ) ∈ A ∧ ∃ γ : Path x x,
    Subtype.val '' range γ ⊆ A ∧ ¬ γ.Homotopic (Path.refl x)

/- Paper 1.9; source/MCWD.pdf.
Let f be a meromorphic function with an essentially thin infinitesimally semi-contracting
wandering domain U. Then δₙ(z)→ 0 for all z∈ U, and there are
n₀≥ 0 and a sequence (Aₙ)_(n=n_0)^∞ of homotopically non-trivial open topological annuli Aₙ⊂ Uₙ
such that f(Aₙ)⊂ Aₙ₊₁ for all n≥ n₀, f|_(A_n) is a covering map onto its image, Mod Aₙ→ ∞ as n→+∞,
and for any compact subset K⊂ U, there exists N≥ 0 such that fⁿ(K)⊂ Aₙ for n≥ N. Furthermore, U
admits a unique contracting singular foliation, which is dynamical and harmonic.
-/
theorem theorem_1_9
    (f : ℂ → ℂ) (hf : IsMeromorphic f) {U : Set ℂ} (hU : IsWanderingDomain f U)
    (hthin : IsEssentiallyThin f U) (hsemi : IsInfinitesimallySemiContracting f U) :
    (∀ w : U, Tendsto (fun n => orbitRadius f U n w) atTop (𝓝 0)) ∧
    ∃ (C : SingularFoliation U) (A : ℕ → Set ℂ) (n₀ : ℕ),
      (∀ n ≥ n₀,
        IsOpen (A n) ∧ A n ⊆ forwardDomain f U n ∧
        homotopicallyNontrivialIn (A n) (forwardDomain f U n) ∧
        IsDoublyConnected (A n) ∧
        f '' A n ⊆ A (n+1) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => f x))) ∧
      Tendsto (fun n => annulusModulus (A n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop,
        f^[n] '' K ⊆ A n) ∧
      planeDynamicalFoliation f U C ∧ planeHarmonicFoliation C ∧
      planeContractingFoliation f U C ∧
      (∀ E : SingularFoliation U, planeContractingFoliation f U E →
        E = C) := by
  sorry

/-! ## Theorem quoted in the introduction -/

/- Paper A; source/MCWD.pdf.
\cite{BEFRS19}, Theorem A

Let f:ℂ→ℂ be an entire function with a simply connected wandering domain U. Define the set

E ≔ {(z, w)∈ U× U: fᵏ(z) = fᵏ(w) for some k≥ 0}.

    (i) If U is infinitesimally contracting, then d_(U_n)(fⁿ(z), fⁿ(w))→ 0 for all z and w in U;
    (ii) If U is infinitesimally semi-contracting, then
      for all (z, w)∈ (U× U)∖ E, there is c(z,w)>0 such that
        d_(U_n)(fⁿ(z), fⁿ(w))→ c(z, w) > 0 but d_(U_n)(fⁿ(z), fⁿ(w))≠ c(z, w) for all n;
    (iii) If U is infinitesimally eventually isometric, then there exists N≥ 0 such that, for all
(z,w)∈ (U× U)∖ E, there is c(z,w)>0 with
      d_(U_n)(fⁿ(z), fⁿ(w)) = c(z, w) for n≥ N.
-/
theorem theorem_A
    (f : ℂ → ℂ) (hf : IsMeromorphic f)
    (hent : AnalyticOnNhd ℂ f Set.univ)
    {U : Set ℂ} (hU : IsWanderingDomain f U) (hsc : IsSimplyConnected (U : Set ℂ)) :
    (IsInfinitesimallyContracting f U → IsGloballyContracting f U) ∧
    (IsInfinitesimallySemiContracting f U → IsGloballySemiContracting f U) ∧
    (IsInfinitesimallyEventuallyIsometric f U →
      IsGloballyEventuallyIsometric f U) := by
  sorry

end MCWDClassificationPalomar
