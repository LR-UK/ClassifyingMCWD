module
public import DefinitionSections.Section01
public import DefinitionSections.Section02

/-!
# Statement companion — Section 2

Source: source/MCWD.pdf.
This file preserves the paper's statements for reading and checking.
The deliberate sorry placeholders are statement-only; SectionSolutions.lean supplies
the corresponding proved declarations. This file is not selected by the
introduction-only Palomar Comparator configuration and is not a proof dependency.
-/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open Set Function Filter Metric Topology TopologicalSpace MeasureTheory MCWDClassification AreaDeficit.Surfaces
open scoped Manifold ContDiff ENNReal BigOperators

/- Paper 1.10; source/MCWD.pdf.
A non-autonomous system of holomorphic maps between hyperbolic Riemann surfaces -- or, more succinctly, a non-autonomous system on hyperbolic surfaces -- is a sequence F = (Uₙ,fₙ)ₙ₌₀^∞, where each Uₙ is a hyperbolic Riemann surface and each fₙ: Uₙ→ Uₙ₊₁ is non-constant and holomorphic.
-/
/-- A non-autonomous sequence of hyperbolic Riemann surfaces and nonconstant holomorphic
maps between successive surfaces. -/
abbrev HyperbolicSystem := MCWDClassification.HyperbolicSystem

/-! ## Section 2 -/


/- Paper 2.1; source/MCWD.pdf.
Realising prescribed wandering dynamics

Let (Xₙ)_(n≥ 0)⊂ ℂ be a sequence of pairwise disjoint compact sets such that Xₙ→∞ as n→∞. Let φ be an open
holomorphic function defined in
a neighbourhood of X≔ ⋃ₙ₌₀^∞ Xₙ such that
φ(Xₙ)⊂ Xₙ₊₁ and φ(∂ Xₙ)⊂ ∂ Xₙ₊₁ for all
n≥ 0. Let (εₙ)_(n≥ 0) be a sequence of positive numbers. Then there exists a meromorphic function f:ℂ→ℂ̂ and a 𝒞^∞ diffeomorphism
θ: ℂ→ℂ such that

    (1) f∘θ = θ∘ φ on X;
    (2) θ(∂ X) ⊂ J(f);
    (3) θ is conformal on $\intr(X)$; and
    (4) |θ(z) - z| ≤ εₙ for z∈ Xₙ.
-/
theorem theorem_2_1
    (K : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K n, R < ‖z‖)
    (U : Set ℂ) (hU : IsOpen U) (hKU : ∀ n, K n ⊆ U)
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ U)
    (ho : IsOpenMap (fun z : U => φ z))
    (hmaps : ∀ n, MapsTo φ (K n) (K (n + 1)))
    (hfront : ∀ n, MapsTo φ (frontier (K n)) (frontier (K (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (G : ℂ → ℂ), IsMeromorphic G ∧ ∃ Θ : ℂ ≃ₜ ℂ,
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      EqOn (fun z => FunctionTheory.meromorphicSphereValue G (Θ z))
        (fun z => (Θ (φ z) : OnePoint ℂ)) (⋃ n, K n) ∧
      Θ '' frontier (⋃ n, K n) ⊆ juliaSet G ∧
      DifferentiableOn ℂ (Θ : ℂ → ℂ) (interior (⋃ n, K n)) ∧
      ∀ n z, z ∈ K n → ‖Θ z - z‖ ≤ ε n := by
  sorry

/- Paper 2.2; source/MCWD.pdf.
Hyperbolic distortion

 Let f: U→ V be a holomorphic map between hyperbolic Riemann surfaces, and let
   z₀∈ U. The hyperbolic distortion of f at z₀ is

\begin{equation}

       \| \Deriv f(z_0)\|_U^V \defeq \lim_{z\to z_0} \frac{d_V(f(z),f(z_0))}{d_U(z,z_0)}.
       \end{equation}
-/
/-- Hyperbolic derivative norm of a map, computed from covering-induced densities and its
derivative in complex charts. -/
abbrev hyperbolicDistortion {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N) (f : M → N) (x : M) : ℝ :=
  q.density (chartAt ℂ (f x)) (f x) *
    ‖deriv ((chartAt ℂ (f x)) ∘ f ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)‖ /
    p.density (chartAt ℂ x) x

/- Paper 2.3; source/MCWD.pdf.
Schwarz--Pick theorem

Let f: U→ V be a holomorphic map between hyperbolic Riemann surfaces. Then

‖D f(z)‖_U^V ≤ 1  for all z∈ U,

with equality if and only if f: U→ V is an unbranched covering map.
-/
theorem theorem_2_3 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ∀ x, hyperbolicDistortion p q f x ≤ 1 ∧
      (hyperbolicDistortion p q f x = 1 ↔ IsCoveringMap f ∧ Surjective f) := by
  sorry

/- Paper 2.4; source/MCWD.pdf.
Schwarz--Pick theorem for hyperbolic distortion

 Let f: U→ V be a holomorphic map between hyperbolic Riemann surfaces but not a covering map. Then, for all z,w∈ U,

d_𝔻(‖D f(z)‖_U^V ,‖D f(w)‖_U^V) ≤  2d_U(z,w).
-/
theorem theorem_2_4 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hnot : ¬ (IsCoveringMap f ∧ Surjective f)) (z w : M) :
    RiemannDynamics.hyperbolicDistDisk
      (hyperbolicDistortion p q f z : ℂ) (hyperbolicDistortion p q f w : ℂ) ≤
        2 * coverDistance p z w := by
  sorry

/- Paper 2.5; source/MCWD.pdf.
Non-autonomous iteration

Let F=(Uₙ,fₙ)ₙ₌₀^∞ be a non-autonomous system on hyperbolic surfaces, and let z₀∈ U₀. For k,n≥ 0, we define

fₙᵏ ≔ fₙ₊ₖ₋₁… fₙ : Uₙ→ Uₙ₊ₖ.

The sequence (zₙ)ₙ₌₀^∞ defined by zₙ≔ f₀ⁿ(z₀)∈ Uₙ is called the orbit of z₀. As in \eqref{eq:distortionseq}, we define the sequence of hyperbolic distortions along the orbit of z₀ by

λₙ(z₀) ≔ λₙ(z₀,F) ≔ ‖D fₙ(zₙ)‖_(U_n)^(Uₙ₊₁).
-/
/- The preferred-lift data are displayed as MCWDClassification.PreferredDiscLift in DefinitionSections/Section02.lean. -/

/- Paper 2.6; source/MCWD.pdf.
Preferred lifts

Let F=(Uₙ,fₙ)ₙ₌₀^∞ be a non-autonomous system on hyperbolic surfaces, and let
z₀∈ U₀ with orbit (zₙ)ₙ₌₀^∞.

There are sequences (πₙ)ₙ₌₀^∞ of universal covering maps
πₙ: 𝔻→ Uₙ and non-constant holomorphic functions
gₙ: 𝔻→𝔻 with the following properties for n≥ 0:

 (i) πₙ(0)=zₙ;
 (ii) gₙ(0)=0;
 (iii) fₙ∘ πₙ = πₙ₊₁∘ gₙ;
 (iv) if zₙ is not a critical point of fₙ, then gₙ'(0)>0.

We say that G = (𝔻,gₙ)ₙ₌₀^∞, which is a non-autonomous system on 𝔻,
 is a preferred lift of the
 system F (via the universal coverings (πₙ)ₙ₌₀^∞). The system G satisfies

gₙ'(0) = λₙ(0,G) = λₙ(z₀,F)

 for all n≥ 0.
-/
theorem lemma_2_6 (F : HyperbolicSystem) (z : F.U 0) :
    ∃ L : PreferredDiscLift F z,
      let p := L.cover
      let g := L.map
      ∀ n,
        (p n).projection discZero = F.orbit z n ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g n) ∧
        (¬ ∃ c : unitDisc, ∀ u, g n u = c) ∧
        g n discZero = discZero ∧
        F.map n ∘ (p n).projection = (p (n + 1)).projection ∘ g n ∧
        deriv (planeExtension (fun u => (g n u : ℂ))) 0 =
          (L.toSystem.distortion n discZero : ℂ) ∧
        L.toSystem.distortion n discZero = F.distortion n z ∧
        ‖deriv (planeExtension (fun u => (g n u : ℂ))) 0‖ = F.distortion n z ∧
        (deriv ((chartAt ℂ (F.map n (F.orbit z n))) ∘ F.map n ∘
          (chartAt ℂ (F.orbit z n)).symm) ((chartAt ℂ (F.orbit z n)) (F.orbit z n)) ≠ 0 →
          0 < (deriv (planeExtension (fun u => (g n u : ℂ))) 0).re) := by
  sorry

/- Paper 2.7; source/MCWD.pdf.
Let X be a locally compact metrisable topological space, and let 𝒞(X) denote the set of all closed subsets of X. We say that a sequence
(Cₙ)ₙ₌₀^∞⊂𝒞(X) of subsets converges geometrically to C∈ 𝒞(X) if and only if both of the following hold:

    (i) Any x∈ X for which there exists a subsequence (nₖ)ₖ₌₀^∞ and points xₖ∈ C_(n_k) such that xₖ→ x as k→+∞ satisfies x∈ C; and
    (ii) For any x∈ C, there exist n₀≥ 0 and a sequence (xₙ)_(n=n_0)^∞ with xₙ∈ Cₙ such that xₙ→ x.
-/
/-- Geometric convergence of closed sets: subsequential point limits lie in the limit set,
and every limit-set point is approached by points of all sufficiently late sets. -/
abbrev geometricallyConverges {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (D : Set X) : Prop :=
  (∀ (k : ℕ → ℕ),StrictMono k → ∀ (x : ℕ → X) (a : X),
    (∀ n,x n ∈ C (k n)) → Tendsto x atTop (𝓝 a) → a ∈ D) ∧
  (∀ a ∈ D,∃ x : ℕ → X,(∀ᶠ n in atTop,x n ∈ C n) ∧ Tendsto x atTop (𝓝 a))

/- Paper 2.8; source/MCWD.pdf.
Geometric topology for closed subgroups \cite{BP92}*{Lemma E.1.4}

The subset $\mathcal{S}$ of all closed subgroups of Aut(𝔻) is compact in the geometric topology.
-/
theorem theorem_2_8 : CompactSpace (ClosedSubgroup DiscAut) := by
  sorry

/- Paper 2.9; source/MCWD.pdf.
Continuous limit groups

Suppose that (Γₙ)ₙ₌₀^∞ is a sequence of torsion-free Fuchsian groups that converges to a group $\Gamma\in \mathcal{S}$. Furthermore suppose that there is a sequence (γₙ)ₙ₌₀^∞ with γₙ∈Γₙ∖{id} such that γₙ→id as n→∞.

Then Γ is a continuous one-parameter subgroup of Aut(𝔻). More precisely, Γ is conjugate either to the group of real translations on the upper half-plane, or to the group of real translations on a horizontal bi-infinite strip.
-/
theorem theorem_2_9 (H : ℕ → ClosedSubgroup DiscAut) (Γ : ClosedSubgroup DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : geometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut))
    (γ : ∀ n, H n) (hγ : ∀ n, γ n ≠ 1)
    (hconv : Tendsto (fun n => (γ n : DiscAut)) atTop (𝓝 1)) :
    ConformallyConjugateToTranslations Γ translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧
        ConformallyConjugateToTranslations Γ (translationStrip height) := by
  sorry

/- Paper 2.10; source/MCWD.pdf.
Injectivity radius

Let X be a hyperbolic Riemann surface, and let p∈ X. The injectivity radius of X at p is

\[ \inj_X(p) \defeq \inf\{\ell_X(\gamma)/2\colon \text{γ⊂ X is a non-trivial loop through p}\}. \]

If X is simply connected, we define inj_X(p) to be infinite.
-/
/-- Extended hyperbolic path length for a surface equipped with a disc covering. -/
abbrev hyperbolicPathLength {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    {x y : M} (γ : Path x y) : ℝ≥0∞ := MCWDClassification.hyperbolicPathLength p γ

/-- Half the infimum of lengths of non-null-homotopic loops based at x; ∞ if there are no
such loops. -/
abbrev injectivityRadius {M : Type*} [TopologicalSpace M] [T1Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (x : M) : ℝ≥0∞ :=
  ⨅ γ : {γ : Path x x // ¬ γ.Homotopic (Path.refl x)},
    hyperbolicPathLength p γ.val / 2

/- Paper 2.11; source/MCWD.pdf.
Injectivity radii in terms of universal coverings

Let X be a multiply connected
hyperbolic Riemann surface, let p∈ X, and let π:𝔻→ X be a universal covering map such that π(0) = p. Let $\tilde p\in \pi^{-1}(p)\setminus\{0\}$
 be a point such that

\[ d\defeq d_{\DD}(0, \tilde p) = \min\{d_{\DD}(0,\tilde p)\colon \tilde{p}\in\DD\setminus\{0\}, \pi(\tilde{p}) = p\}. \]

Then inj_X(p) = d/2.
-/
theorem lemma_2_11 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M) (x : M)
    (hp : p.projection discZero = x) (b : unitDisc)
    (hb : p.projection b = x) (hb0 : b ≠ discZero)
    (hmin : ∀ c : unitDisc, p.projection c = x → c ≠ discZero →
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk 0 (c : ℂ)) :
    injectivityRadius p x = ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) / 2) := by
  sorry


end MCWDClassificationPalomar
