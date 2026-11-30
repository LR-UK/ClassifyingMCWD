module
public import DefinitionSections.SurfaceConformalModels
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
public import MCWDClassification.Readable.PlaneRealisation
public import MCWDClassification.Readable.TopologicalFoliationTheorems
public import MCWDClassification.Readable.TopologicalSectionFour
/-! Proof interfaces for the section companions and external results. Source:
source/MCWD.pdf. This module does not import Challenge
or the independent definition-only surface modules. -/
@[expose] public section
noncomputable section
namespace MCWDClassificationPalomar
open MCWDClassification AreaDeficit.Surfaces Function Set Filter Metric
open Topology TopologicalSpace MeasureTheory
open scoped Manifold BigOperators Topology ContDiff ENNReal
open Implementation
/-- A non-autonomous sequence of hyperbolic Riemann surfaces and nonconstant holomorphic
maps between successive surfaces. -/
abbrev HyperbolicSystem := MCWDClassification.HyperbolicSystem

/-- Hyperbolic derivative norm of a map, computed from covering-induced densities and its
derivative in complex charts. -/
abbrev hyperbolicDistortion {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    (p : DiscCover M) (q : DiscCover N) (f : M → N) (x : M) : ℝ :=
  q.density (chartAt ℂ (f x)) (f x) *
    ‖deriv ((chartAt ℂ (f x)) ∘ f ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x)‖ /
    p.density (chartAt ℂ x) x

/-- Geometric convergence of closed sets: subsequential point limits lie in the limit set,
and every limit-set point is approached by points of all sufficiently late sets. -/
abbrev geometricallyConverges {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (D : Set X) : Prop :=
  (∀ (k : ℕ → ℕ),StrictMono k → ∀ (x : ℕ → X) (a : X),
    (∀ n,x n ∈ C (k n)) → Tendsto x atTop (𝓝 a) → a ∈ D) ∧
  (∀ a ∈ D,∃ x : ℕ → X,(∀ᶠ n in atTop,x n ∈ C n) ∧ Tendsto x atTop (𝓝 a))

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


/-- The filled hull of a plane set with the set itself removed. -/
def planarBoundedSide (C : Set ℂ) : Set ℂ := TauCeti.filledHull C \ C

/-- Plane embeddings of the system surfaces, with marked orbit at 1, omission of 0, and the
separation and height-order normalisations used in Proposition 5.2. -/
structure NormalizedPlanarSystem
    (F : HyperbolicSystem) (z : F.U 0)
    (u : (n : ℕ) → C(F.U n, ℝ))
    (D : (n : ℕ) → SingularFoliation (F.U n)) where
  embedding : (n : ℕ) → F.U n → ℂ
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (embedding n)
  open_embedding : ∀ n, Topology.IsOpenEmbedding (embedding n)
  base_one : ∀ n, embedding n (F.orbit z n) = 1
  avoids_zero : ∀ n x, embedding n x ≠ 0
  base_separation : ∀ᶠ n in atTop,
    (0 : ℂ) ∈ planarBoundedSide (embedding n '' (D n).leaf (F.orbit z n))
  height_order : ∀ x y : F.U 0, u 0 y < u 0 x → ∀ᶠ n in atTop,
    embedding n '' (D n).leaf (F.orbit y n) ⊆
      planarBoundedSide (embedding n '' (D n).leaf (F.orbit x n))

/-- The infimum of inner radii r ∈ [0,1] for which the round annulus r < ‖z‖ < 1 lies in Ω. -/
def minimalInnerRadius (Ω : Set ℂ) : ℝ :=
  sInf {r : ℝ | r ∈ Icc 0 1 ∧ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ⊆ Ω}

/-- Every embedded Jordan curve disconnects the surface: the genus-zero convention used
here. -/
abbrev surfaceGenusZero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, TauCeti.IsJordanCurve C → ¬ IsPreconnected Cᶜ

/-- There exists a continuous curve approaching the end e along which u tends to the
specified filter l. -/
abbrev endCurveLimit {X Z : Type*} [TopologicalSpace X]
    (e : SurfaceEnd X) (u : X → Z) (l : Filter Z) : Prop :=
  ∃ γ : C(ℝ, X),
    (∀ (K : Set X) (hK : IsCompact K), ∀ᶠ t : ℝ in atTop, γ t ∈ e.region K hK) ∧
      Tendsto (u ∘ γ) atTop l

/-- The filter of non-tangential approach to ζ inside the unit disc, with the specified
Stolz bound C. -/
abbrev stolzApproach (ζ : ℂ) (C : ℝ) : Filter unitDisc :=
  comap Subtype.val (𝓝 ζ) ⊓
    𝓟 {z | ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖)}

/-- The parametrisation of the unit circle by angles modulo 2π. -/
abbrev angularCircleMap : AddCircle (2 * Real.pi) → ℂ :=
  fun t => fourier 1 t

/-- Normalised angular measure on the unit circle, viewed as a measure on ℂ. -/
abbrev unitDiscAngularHarmonicMeasure : Measure ℂ := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact
  Measure.map angularCircleMap
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))

/-- Harmonic measure on the unit circle with pole z, given by the Poisson-kernel density
relative to normalised angular measure. -/
abbrev discPoissonHarmonicMeasure (z : unitDisc) : Measure ℂ :=
  unitDiscAngularHarmonicMeasure.withDensity
    (fun ζ => ENNReal.ofReal (poissonKernel 0 (z : ℂ) ζ))

/-- Unit-circle directions along which the disc covering tends non-tangentially to an end
belonging to E. -/
abbrev endLimitDirections
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (E : Set (MCWDClassification.SurfaceEnd M)) : Set ℂ :=
  {ζ | ‖ζ‖ = 1 ∧ ∃ e ∈ E, ∀ C : ℝ, 0 ≤ C →
    ∀ (K : Set M) (hK : IsCompact K),
      ∀ᶠ a in stolzApproach ζ C, p.projection a ∈ e.region K hK}

/-- Harmonic measure of a set of surface ends, computed from the corresponding covering-disc
boundary directions. -/
abbrev endHarmonicMeasure
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (z : unitDisc)
    (E : Set (MCWDClassification.SurfaceEnd M)) : ℝ≥0∞ :=
  discPoissonHarmonicMeasure z (endLimitDirections p E)

namespace ProofAdapters
private def toPlanarDataWithAnalyticModel
    {F : HyperbolicSystem} {z : F.U 0} {u : (n : ℕ) → C(F.U n, ℝ)}
    {D : (n : ℕ) → SingularFoliation (F.U n)}
    (N : NormalizedPlanarSystem F z u D)
    (E : (n : ℕ) → MCWDClassification.SingularAnalyticFoliation (F.U n))
    (hE : ∀ n x, (E n).leaf x = (D n).leaf x) :
    Prop52NormalizedPlaneData F z u E where
  embedding := N.embedding
  holomorphic := N.holomorphic
  open_embedding := N.open_embedding
  base_one := N.base_one
  avoids_zero := N.avoids_zero
  base_separation := by
    simpa only [hE, planarBoundedSide, prop52BoundedSide] using N.base_separation
  height_order := by simpa only [hE, planarBoundedSide, prop52BoundedSide] using N.height_order
end ProofAdapters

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
  exact Implementation.planeRealisation K hK hdis hescape U hU hKU φ hφ ho hmaps hfront ε hε

theorem theorem_2_3 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ∀ x, hyperbolicDistortion p q f x ≤ 1 ∧
      (hyperbolicDistortion p q f x = 1 ↔ IsCoveringMap f ∧ Surjective f) := by
  exact MCWDClassification.theorem_2_3 p q hf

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
  exact MCWDClassification.theorem_2_4 p q hf hnot z w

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
  obtain ⟨L⟩ := MCWDClassification.nonempty_preferredDiscLift F z
  refine ⟨L, ?_⟩
  dsimp only
  intro n
  refine ⟨L.cover_zero n, L.holomorphic n, L.nonconstant n, L.map_zero n,
    L.intertwines n, ?_, L.distortion_zero n, L.derivative_norm n, L.positive_at_regular n⟩
  rw [L.distortion_zero n]
  exact L.derivative_eq n

theorem theorem_2_8 : CompactSpace (ClosedSubgroup DiscAut) := by
  exact MCWDClassification.discSubgroup_geometric_compact

theorem theorem_2_9 (H : ℕ → ClosedSubgroup DiscAut) (Γ : ClosedSubgroup DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : geometricallyConverges (fun n => (H n : Set DiscAut)) (Γ : Set DiscAut))
    (γ : ∀ n, H n) (hγ : ∀ n, γ n ≠ 1)
    (hconv : Tendsto (fun n => (γ n : DiscAut)) atTop (𝓝 1)) :
    ConformallyConjugateToTranslations Γ translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧
        ConformallyConjugateToTranslations Γ (translationStrip height) := by
  exact MCWDClassification.theorem_2_9 H Γ hH hlim γ hγ hconv

theorem lemma_2_11 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M] [ConnectedSpace M]
    (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M) (x : M)
    (hp : p.projection discZero = x) (b : unitDisc)
    (hb : p.projection b = x) (hb0 : b ≠ discZero)
    (hmin : ∀ c : unitDisc, p.projection c = x → c ≠ discZero →
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) ≤
        RiemannDynamics.hyperbolicDistDisk 0 (c : ℂ)) :
    injectivityRadius p x = ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) / 2) := by
  exact MCWDClassification.lemma_2_11 p hnot x hp b hb hb0 hmin

theorem lemma_3_1 {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w < 1) :
    RiemannDynamics.hyperbolicDistDisk (z : ℂ) (w : ℂ) =
      Real.log ((1 + w) / (1 - w) * ((1 - z) / (1 + z))) := by
  exact MCWDClassification.lemma_3_1 hz hzw hw

theorem lemma_3_2 {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N] [ConnectedSpace N]
    (p : DiscCover M) (q : DiscCover N) {f : M → N}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (z w : M) :
    Real.exp (-2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) ≤
      1 - hyperbolicDistortion p q f z ∧
    1 - hyperbolicDistortion p q f z ≤
      Real.exp (2 * coverDistance p z w) * (1 - hyperbolicDistortion p q f w) := by
  exact MCWDClassification.lemma_3_2 p q hf z w

theorem proposition_3_3 (F : HyperbolicSystem) (z w : F.U 0) :
    (∀ n : ℕ,
      Real.exp (-2 * F.orbitDistance 0 z w) * (1 - F.distortion n w) ≤
        1 - F.distortion n z ∧
      1 - F.distortion n z ≤
        Real.exp (2 * F.orbitDistance 0 z w) * (1 - F.distortion n w)) ∧
    (Summable (fun n => 1 - F.distortion n z) ↔
      Summable (fun n => 1 - F.distortion n w)) ∧
    (Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n z)) atTop atTop ↔
      Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, (1 - F.distortion n w)) atTop atTop) ∧
    (Set.Finite {n | 1 - F.distortion n z ≠ 0} ↔
      Set.Finite {n | 1 - F.distortion n w ≠ 0}) := by
  exact MCWDClassification.proposition_3_3 F z w

theorem proposition_3_4 (F : HyperbolicSystem) (z : F.U 0) (nk : ℕ → ℕ)
    (hz : Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit z (nk k)))
      atTop (nhds 0)) :
    ∀ w : F.U 0,
      Tendsto (fun k => injectivityRadius (F.discCover (nk k)) (F.orbit w (nk k)))
        atTop (nhds 0) := by
  exact MCWDClassification.proposition_3_4 F z nk hz

theorem lemma_4_1 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z) :
    ∃ G : ℕ → unitDisc → unitDisc,
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      (F.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (L.toSystem.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ k in atTop, G k = id) ∧
      (F.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (L.toSystem.InfinitesimallySemiContracting ↔
        TendstoLocallyUniformly G id atTop ∧ ∀ k, G k ≠ id) ∧
      (F.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (L.toSystem.InfinitesimallyContracting ↔ ∀ k u, G k u = discZero) ∧
      (F.InfinitesimallyContracting → F.GloballyContracting ∧ L.toSystem.GloballyContracting) := by
  exact MCWDClassification.lemma_4_1 F z L

theorem corollary_4_2 (F : HyperbolicSystem) :
    F.InfinitesimallyContracting → F.GloballyContracting := by
  exact F.globallyContracting_of_infinitesimallyContracting

theorem lemma_4_3 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut)
      (ψ : (k : ℕ) → discDeckGroup (L.cover k) →* discDeckGroup (L.cover (k + 1)))
      (Ψ : (k : ℕ) → discDeckGroup (L.cover k) →* Γ),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ u, G k u = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ L.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      geometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      IsTorsionFreeSubgroup Γ.toSubgroup ∧
      (∀ k γ u, L.map k (γ.val.val u) = (ψ k γ).val.val (L.map k u)) ∧
      (∀ k γ u, G k (γ.val.val u) = (Ψ k γ).val.val (G k u)) ∧
      (((Γ : Set DiscAut) = {1} ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
        ∃ N : ℕ, (∀ n ≥ N, F.orbitInjectivityRadius n z < ⊤) ∧
          ∀ m ≥ N, ∀ n ≥ m, F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∧
      (DiscreteTopology Γ ↔ F.EssentiallyThick) ∧
      (DiscreteTopology Γ ↔
        ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) ∧
      (¬ DiscreteTopology Γ →
        ConformallyConjugateToTranslations Γ translationHalfPlane ∨
          ∃ height : ℝ, 0 < height ∧
            ConformallyConjugateToTranslations Γ (translationStrip height)) ∧
      (F.InfinitesimallyEventuallyIsometric → ∃ N : ℕ, ∀ k ≥ N,
        (∀ γ : discDeckGroup (L.cover k), (ψ k γ).val = γ.val) ∧
        (∀ γ : discDeckGroup (L.cover k), (Ψ k γ).val = γ.val)) := by
  exact MCWDClassification.lemma_4_3 F z L hF

theorem corollary_4_4 (F : HyperbolicSystem)
    (hF : F.InfinitesimallyEventuallyIsometric) (hthin : F.EssentiallyThin) :
    ∃ N : ℕ, ∀ n ≥ N, MCWDClassificationPalomar.IsDoublyConnected (F.U n) ∧
      IsCoveringMap (F.map n) ∧ Surjective (F.map n) ∧
      ∀ y : F.U (n + 1), Finite {x : F.U n // F.map n x = y} := by
  simpa only [Implementation.isDoublyConnected_iff] using
    MCWDClassification.corollary_4_4 F hF hthin

theorem theorem_4_5
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : (n : ℕ) → discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : (n : ℕ) → SingularFoliation (F.U n))
      (Cu Lu : ℕ → SingularFoliation unitDisc),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic ∧
        (Cu n).IsHarmonic ∧ (Lu n).IsHarmonic) ∧
      (∀ n,
        (∀ a, (Cu n).leaf a = levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (Lu n).leaf a = levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ (γ : discDeckGroup (P.cover n)) a,
          γ.val.val '' (Cu n).leaf a = (Cu n).leaf (γ.val.val a) ∧
          γ.val.val '' (Lu n).leaf a = (Lu n).leaf (γ.val.val a)) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Cu n).leaf a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Lu n).leaf a) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x)))) ∧
      ∀ (w : F.U 0) (Q : PreferredDiscLift F w)
        (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
        (ψ : unitDisc → ℂ) (D K : (n : ℕ) → SingularFoliation (F.U n)),
        (∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate Q.map k n) (J k) atTop) →
        EventuallyGeometricallyConverges
          (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ → Injective ψ →
        (∀ γ : B, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ t : ℝ, ∃ γ : B, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ n a, (D n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).im) a) →
        (∀ n a, (K n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).re) a) →
        ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by
  exact TopologicalImplementation.sectionFourFoliations F z P hF hthin

theorem theorem_4_6
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (φ : unitDisc → ℂ) (C L : (n : ℕ) → SingularFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
    (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic) ∧
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y)) ∧
      ((¬ F.InfinitesimallyEventuallyIsometric ∨
          ¬ ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n)) →
        ¬ ∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c)) := by
  exact TopologicalImplementation.sectionFourDynamicalFoliations F z P hF hthin

theorem theorem_4_7
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (D : (n : ℕ) → SingularFoliation (F.U n)) (N : ℕ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n, (D n).IsHarmonic) ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (¬ ∃ x : F.U 0, K ⊆ (D 0).leaf x) →
        ∃ B : (n : ℕ) → TopologicalSpace.Opens (F.U (n + N)),
          (∀ᶠ n in atTop,
            (∀ x ∈ K, TauCeti.IsJordanCurve ((D (n + N)).leaf (F.orbit x (n + N))) ∧
              homotopicallyNontrivialSubset ((D (n + N)).leaf (F.orbit x (n + N)))) ∧
            homotopicallyNontrivialSubset
              ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
              (((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ≃ₜ
                {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
            interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) = B n ∧
            (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
              closure (B n : Set (F.U (n + N))) ∧
            ∃ hmap : MapsTo (F.map (n + N))
                ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K))
                ((D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)),
              IsCoveringMap (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K))) ∧
              Surjective (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)))) ∧
          Tendsto (fun n => surfaceAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  exact TopologicalImplementation.sectionFourOrbitAnnuli P hF hthin

theorem proposition_4_8 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric ∨ F.InfinitesimallySemiContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) ∧
      geometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      (∀ a : unitDisc, closure (F.grandOrbit ((L.cover 0).projection a)) =
        (L.cover 0).projection '' ((G 0) ⁻¹' {v | ∃ γ : Γ, γ.val.val (G 0 a) = v})) ∧
      (F.EssentiallyThick → ∀ w : F.U 0, IsDiscrete (F.grandOrbit w)) ∧
      (F.EssentiallyThin → ∀ w : F.U 0, ¬ IsDiscrete (F.grandOrbit w) ∧
        interior (closure (F.grandOrbit w)) = ∅) := by
  exact MCWDClassification.proposition_4_8 F z L hF

theorem theorem_5_1
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (z : F.U 0) (L : PreferredDiscLift F z), ∃ H : ClosedSubgroup DiscAut,
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H ∧
    ∃ (u : (n : ℕ) → C(F.U n, ℝ)) (C : (n : ℕ) → SingularFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        (∃ x y, u n x ≠ u n y) ∧
        (∀ x, (C n).leaf x = levelComponent (u n : F.U n → ℝ) x) ∧
        ∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
      (∀ k a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
      ((ConformallyConjugateToTranslations H translationHalfPlane ∧
          (⋃ n, range (u n)) = Ioi (0 : ℝ)) ∨
        (∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations H (translationStrip height) ∧
          (⋃ n, range (u n)) = Ioo (0 : ℝ) 1)) ∧
      ∀ v : (n : ℕ) → F.U n → ℝ,
        (∀ n, RiemannDynamics.MHarmonicOn (v n) univ) →
        (∀ n x, v n x = v (n + 1) (F.map n x)) →
        ((∀ n x, levelComponent (u n : F.U n → ℝ) x = levelComponent (v n) x) ↔
          ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b) := by
  obtain ⟨z, L, H, hg, u, _Cold, hu, hlevels, _hcontract, hrange, huniq⟩ :=
    MCWDClassification.theorem_5_1 F hF hthin
  obtain ⟨C, hC, _hH, hmap⟩ :=
    MCWDClassification.exists_topological_contracting_foliations_for_distance_levels
      F hF hthin (fun n => u n) hlevels
  refine ⟨z, L, H, hg, u, (fun n => TopologicalImplementation.fromSurfaceSingularFoliation (C n)),
    ?_, hlevels, ?_, hrange, huniq⟩
  · intro n
    obtain ⟨hh, hp, hr, hn, _hc, _hm⟩ := hu n
    exact ⟨hh, hp, hr, hn, hC n, hmap n⟩
  · intro k a x y hx hy
    apply (hlevels k x y).mp
    change x ∈ (C k).leaf a at hx
    change y ∈ (C k).leaf a at hy
    rw [hC k a] at hx hy
    exact (levelComponent_subset (u k : F.U k → ℝ) a hx).trans
      (levelComponent_subset (u k : F.U k → ℝ) a hy).symm

theorem proposition_5_2
    (F : HyperbolicSystem) (z : F.U 0)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (u : (n : ℕ) → C(F.U n, ℝ))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (hrange : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 ∨
      (⋃ n, range (u n)) = Ioi (0 : ℝ))
    (D : (n : ℕ) → SingularFoliation (F.U n))
    (hD : ∀ n x, (D n).leaf x = levelComponent (u n : F.U n → ℝ) x)
    (N : NormalizedPlanarSystem F z u D) :
    let r : ℕ → ℝ := fun n => minimalInnerRadius (range (N.embedding n))
    (∀ᶠ n in atTop, 0 < r n ∧ r n < 1) ∧
    Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly
      (fun n (x : F.U 0) => Real.log ‖N.embedding n (F.orbit x n)‖ / |Real.log (r n)|)
      (fun x => u 0 x / u 0 z - 1) atTop := by
  obtain ⟨_z₁, _L, _H, _hg, v, E, hv, hdv, _hrest⟩ :=
    MCWDClassification.theorem_5_1 F hF hthin
  have hE (n : ℕ) (x : F.U n) : (E n).leaf x = (D n).leaf x := by
    rw [(hv n).2.2.2.2.1 x, hD n x]
    exact levelComponent_eq_of_same_levels (v n) (u n)
      (fun x y => (hdv n x y).trans (hdist n x y).symm) x
  have hElevels (n : ℕ) (x : F.U n) :
      (E n).leaf x = levelComponent (u n : F.U n → ℝ) x :=
    (hE n x).trans (hD n x)
  exact MCWDClassification.theorem_5_2 F z hF hthin u hh hn hrec hdist hrange E hElevels
    (ProofAdapters.toPlanarDataWithAnalyticModel N E hE)

theorem proposition_5_3
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ (z : F.U 0) (P : PreferredDiscLift F z) (H : ClosedSubgroup DiscAut),
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (u : (n : ℕ) → C(F.U n, ℝ)) (C : (n : ℕ) → SingularFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        (∃ x y, u n x ≠ u n y) ∧
        (∀ x, (C n).leaf x = levelComponent (u n : F.U n → ℝ) x) ∧
        ∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ((ConformallyConjugateToTranslations H translationHalfPlane ∧
          (⋃ n, range (u n)) = Ioi (0 : ℝ) ∧
          (∀ n,
            (fun e : SurfaceEnd (F.U n) => e.map (F.map n) (hp n)) ''
                {e | endCurveLimit e (u n) (𝓝 0)} =
              {e | endCurveLimit e (u (n + 1)) (𝓝 0)} ∧
            (fun e : SurfaceEnd (F.U n) => e.map (F.map n) (hp n)) ''
                {e | endCurveLimit e (u n) atTop} =
              {e | endCurveLimit e (u (n + 1)) atTop}) ∧
          (∀ n₀, surfaceGenusZero (F.U n₀) →
            (∀ n ≥ n₀, surfaceGenusZero (F.U n)) ∧ ∀ n,
            Disjoint {e : SurfaceEnd (F.U n) | endCurveLimit e (u n) (𝓝 0)}
              {e | endCurveLimit e (u n) atTop})) ∨
        (∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations H (translationStrip height) ∧
          (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 ∧
          (∀ n,
            (fun e : SurfaceEnd (F.U n) => e.map (F.map n) (hp n)) ''
                {e | endCurveLimit e (u n) (𝓝 0)} =
              {e | endCurveLimit e (u (n + 1)) (𝓝 0)} ∧
            (fun e : SurfaceEnd (F.U n) => e.map (F.map n) (hp n)) ''
                {e | endCurveLimit e (u n) (𝓝 1)} =
              {e | endCurveLimit e (u (n + 1)) (𝓝 1)}) ∧
          (∀ n₀, surfaceGenusZero (F.U n₀) →
            (∀ n ≥ n₀, surfaceGenusZero (F.U n)) ∧ ∀ n,
            Disjoint {e : SurfaceEnd (F.U n) | endCurveLimit e (u n) (𝓝 0)}
              {e | endCurveLimit e (u n) (𝓝 1)}))) := by
  obtain ⟨z, P, H, hH, u, _Cold, hu, hdist, hrange, hmap, hdisjoint⟩ :=
    MCWDClassification.theorem_5_3 F hF hthin hp
  obtain ⟨C, hC, _hHarmonic, hcmap⟩ :=
    MCWDClassification.exists_topological_contracting_foliations_for_distance_levels
      F hF hthin (fun n => u n) hdist
  refine ⟨z, P, H, hH, u,
    (fun n => TopologicalImplementation.fromSurfaceSingularFoliation (C n)),
    ?_, hdist, ?_⟩
  · intro n
    obtain ⟨hh, hp', hr, hn, _hc, _hm⟩ := hu n
    exact ⟨hh, hp', hr, hn, hC n, hcmap n⟩
  · rcases hrange with hparabolic | ⟨height, hheight, hhyperbolic, hrange⟩
    · exact Or.inl ⟨hparabolic.1, hparabolic.2,
        fun n => ⟨hmap n (𝓝 0), hmap n atTop⟩,
        fun n₀ hgenus => ⟨(hdisjoint n₀ hgenus).1,
          fun n => ((hdisjoint n₀ hgenus).2 n).2⟩⟩
    · exact Or.inr ⟨height, hheight, hhyperbolic, hrange,
        fun n => ⟨hmap n (𝓝 0), hmap n (𝓝 1)⟩,
        fun n₀ hgenus => ⟨(hdisjoint n₀ hgenus).1,
          fun n => ((hdisjoint n₀ hgenus).2 n).1⟩⟩

theorem proposition_5_4 (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    (∀ n : ℕ, ∀ q : F.U n, RiemannDynamics.HasGreenFunction q) ∧
      ∀ n : ℕ, ∀ p : DiscCover (F.U n), ∀ᵐ θ : ℝ,
        ∃ e : SurfaceEnd (F.U n), ∀ C : ℝ, 0 ≤ C →
          SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (circleMap 0 1 θ) C) e := by
  exact MCWDClassification.theorem_5_4 F hF hthin

open MeasureTheory

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem theorem_5_5
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ (z : F.U 0) (P : PreferredDiscLift F z) (H : ClosedSubgroup DiscAut),
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (u : (n : ℕ) → C(F.U n, ℝ)) (C : (n : ℕ) → SingularFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        (∃ x y, u n x ≠ u n y) ∧
        (∀ x, (C n).leaf x = levelComponent (u n : F.U n → ℝ) x) ∧
        ∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ((ConformallyConjugateToTranslations H translationHalfPlane ∧
          (⋃ n, range (u n)) = Ioi (0 : ℝ)) ∨
        (∃ height : ℝ, 0 < height ∧
          ConformallyConjugateToTranslations H (translationStrip height) ∧
          (⋃ n, range (u n)) = Ioo (0 : ℝ) 1)) ∧
      (((⋃ n, range (u n)) = Ioo (0 : ℝ) 1) →
        ∀ n (p : DiscCover (F.U n)),
          (∀ a : unitDisc, endHarmonicMeasure p a
            ({e | endCurveLimit e (u n) (𝓝 0)} ∪
             {e | endCurveLimit e (u n) (𝓝 1)}) = 1) ∧
          ((∃ a₀ : unitDisc, endHarmonicMeasure p a₀
              ({e | endCurveLimit e (u n) (𝓝 0)} ∩
               {e | endCurveLimit e (u n) (𝓝 1)}) = 0) →
            (∀ a : unitDisc, endHarmonicMeasure p a
              ({e | endCurveLimit e (u n) (𝓝 0)} ∩
               {e | endCurveLimit e (u n) (𝓝 1)}) = 0) ∧
            (∀ a : unitDisc, u n (p.projection a) =
              (endHarmonicMeasure p a
                {e | endCurveLimit e (u n) (𝓝 1)}).toReal))) ∧
      (((⋃ n, range (u n)) = Ioi (0 : ℝ)) →
        ∀ n (p : DiscCover (F.U n)) (a : unitDisc),
          endHarmonicMeasure p a
            ({e | endCurveLimit e (u n) (𝓝 0)} ∪
             {e | endCurveLimit e (u n) atTop}) = 1 ∧
          endHarmonicMeasure p a {e | endCurveLimit e (u n) (𝓝 0)} = 1) := by
  obtain ⟨z, P, H, hg, u, C, hu, hdist, _hcontract, hrange, _huniq⟩ :=
    MCWDClassificationPalomar.theorem_5_1 F hF hthin
  have hfull := P.harmonic_end_masses_without_genus hF hthin hp u
    (fun n => (hu n).1) (fun n => (hu n).2.2.2.1)
    (fun n => (hu n).2.2.1) hdist
  refine ⟨z, P, H, hg, u, C, hu, hdist, hrange, ?_, ?_⟩
  · intro hr n p
    refine ⟨fun a => hfull.1 hr n p a, ?_⟩
    rintro ⟨a₀, hnull⟩
    exact P.hyperbolic_end_mass_of_null_intersection hF hthin hp u
      (fun n => (hu n).1) (fun n => (hu n).2.2.2.1)
      (fun n => (hu n).2.2.1) hdist hr n p a₀ hnull
  · exact hfull.2

theorem theorem_6_1 (F : HyperbolicSystem) :
    F.GloballyContracting ∨
    (F.EssentiallyThick ∧ F.GloballySemiContracting ∧
      ((∀ z : F.U 0,
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
       (∀ z : F.U 0, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) ∧
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
            F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z))) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallySemiContracting ∧ F.Bimodal ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) ∧
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
          F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∨
    (F.EssentiallyThick ∧ F.LocallyEventuallyIsometric ∧
      ∀ z : F.U 0, ∃ N : ℕ, ∀ n ≥ N,
        F.orbitInjectivityRadius n z = F.orbitInjectivityRadius N z) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallyEventuallyIsometric ∧ F.Trimodal ∧
      (∃ N : ℕ, ∀ n ≥ N, MCWDClassificationPalomar.IsDoublyConnected (F.U n)) ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) := by
  simpa only [Implementation.isDoublyConnected_iff] using MCWDClassification.theorem_6_1 F

theorem lemma_6_2
    (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {U : Opens ℂ} (hU : IsWanderingDomain f U) :
    (∀ n, connectivity (Implementation.forwardDomainOpens f U n) = ⊤) ∨
    (∃ k : ℕ, 3 ≤ k ∧ HasEventualConnectivity f U (k : ℕ∞)) ∨
    (∃ N : ℕ, ∀ n ≥ N,
      connectivity (Implementation.forwardDomainOpens f U n) = 1 ∨
        connectivity (Implementation.forwardDomainOpens f U n) = 2) := by
  have H := (isWanderingDomain_iff f hf.1 U).mp hU
  have hconn (n : ℕ) : connectivity (Implementation.forwardDomainOpens f U n) =
      MCWDClassificationLegacy.connectivity
        (MCWDClassificationLegacy.forwardDomain f U n) :=
    congrArg connectivity (forwardDomain_eq f hf.1 hU n)
  simpa only [HasEventualConnectivity_iff f hf.1 hU,hconn] using
    MCWDClassificationLegacy.lemma_6_2 f hf H

theorem proposition_7_1 :
    ∃ b : ℕ → FunctionTheory.FiniteBlaschkeProduct,
    ∃ U : ℕ → Set ℂ, ∃ r : ℕ → ℝ,
      (∀ n, (b n).degreePred + 1 = 2) ∧
      (∀ n, U n ⊆ Metric.ball (0 : ℂ) 1 ∧ IsOpen (U n) ∧
        IsConnected (U n) ∧ (0 : ℂ) ∈ U n) ∧
      (∀ n, (b n).eval 0 = 0) ∧
      (∀ n, ∃ g : U n → U (n + 1),
        (∀ z, (g z : ℂ) = (b n).eval z) ∧ IsCoveringMap g ∧
          ∀ y : U (n + 1), (g ⁻¹' {y}).ncard = 2) ∧
      StrictMono r ∧ (∀ n, r n ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      ∀ n, InjOn (b n).eval (Metric.ball (0 : ℂ) (r n)) := by
  exact MCWDClassification.proposition_7_1

theorem external_proper_planar_riemann_hurwitz
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d r : ℕ, 0 < d ∧ (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      totalRamification f (U : Set ℂ) = (r : ℕ∞) ∧ r ≤ 2 * d - 2 ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ ↔ sphereConnectivity (V : Set ℂ) < ⊤) ∧
      (sphereConnectivity (U : Set ℂ) = ⊤ ↔ sphereConnectivity (V : Set ℂ) = ⊤) ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ →
        ((sphereConnectivity (U : Set ℂ)).toNat : ℤ) - 2 =
          (d : ℤ) * (((sphereConnectivity (V : Set ℂ)).toNat : ℤ) - 2) + (r : ℤ)) := by
  exact MCWDClassification.proper_holomorphic_global_connectivity_riemann_hurwitz
    U V hUc hVc hm hf hp ho

theorem external_compact_planar_riemann_hurwitz
    (k : Type) [Field k] {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hB : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hBD : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ b, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ d r : ℕ, 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
      DifferentialGeometry.Homology.finiteHomologyType k
        (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) ∧
      totalRamification f ((U : Set ℂ) ∩ f ⁻¹' closure Ω) = (r : ℕ∞) ∧
      DifferentialGeometry.Homology.eulerChar k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) =
        (d : ℤ) * DifferentialGeometry.Homology.eulerChar k (TopCat.of ↥(closure Ω)) - (r : ℤ) := by
  exact MCWDClassification.proper_holomorphic_compact_riemann_hurwitz
    k U V hm hf hp ho Ω hΩ hΩconn hΩc hΩV b hB hBD hΩfront hreg

theorem external_nonproper_bolsch_connectivity
    (f : ℂ → ℂ) (hf : IsTranscendentalMeromorphic f)
    {z : ℂ} (hz : z ∈ fatouSet f) (n : ℕ)
    (g : fatouComponent f (f^[n] z) → fatouComponent f (f^[n + 1] z))
    (hg : ∀ x, (g x : ℂ) = f x) (hp : ¬ IsProperMap g)
    (hthree : 3 ≤ connectivity (fatouComponent f (f^[n + 1] z))) :
    connectivity (fatouComponent f (f^[n] z)) = ⊤ := by
  have hn : ¬ ∃ c, ∀ w, f w = c := by
    rintro ⟨c, hc⟩
    apply hf.2
    refine ⟨Polynomial.C c, 1, one_ne_zero, ?_⟩
    intro a
    exact Filter.Eventually.of_forall (fun z => by simp [hc z])
  let F := MCWDClassificationLegacy.meromorphicMap f hf.1
  have hz' : z ∈ F.fatouSet := by
    change z ∈ MCWDClassificationLegacy.fatouSet f
    rw [←fatouSet_eq f hf.1]
    exact hz
  have he (m : ℕ) : fatouComponent f (f^[m] z) = (F.forwardComponent z m : Set ℂ) :=
    fatouComponent_eq f hf.1 _
  revert hthree hp hg g
  rw [he n,he (n+1)]
  intro g hg hp hthree
  have hg' : g = F.forwardComponentMap hn hz' n := by
    funext x
    exact Subtype.ext (hg x)
  subst g
  exact MCWDClassification.nonproper_bolsch_connectivity F hf.2 hn hz' n hp hthree

end MCWDClassificationPalomar
