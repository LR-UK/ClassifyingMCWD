module
public import StatementSections.Section04
public import DefinitionSections.Section05

/-!
# Statement companion — Section 5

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

/-! ## Section 5 -/

/- Paper 5.1; source/MCWD.pdf.
Harmonic functions for contracting foliations

 Let F = (Uₙ,fₙ)ₙ₌₀^∞ be an essentially thin and non-contracting system of
 holomorphic maps between hyperbolic Riemann surfaces.

 Then there exists a sequence uₙ: Uₙ→ (0,∞) of positive harmonic functions such that uₙ = uₙ₊₁∘ fₙ for all n, and such that the foliation of Uₙ by the level sets of uₙ is the contracting foliation of Uₙ.

  The sequence (uₙ)ₙ₌₀^∞ is unique up to post-composition by a
   non-constant real-affine map ℝ→ℝ, and can be chosen such that its range
  ⋃ₙ uₙ(Uₙ) is either (0,1) (in the hyperbolic case) or (0,∞) (in the parabolic case).
-/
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
  sorry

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

/- Paper 5.2; source/MCWD.pdf.
Limit formula for u₀

Let (uₙ)ₙ₌₀^∞ be as in Theorem 5.1, normalised so that
⋃ₙ₌₀^∞ uₙ(Uₙ) is either (0,1) or (0,∞). Let hₙ be defined by the displayed formula:
hₙ(z) = log |f₀ⁿ(z)| / |log rₙ|.
Then hₙ(z)→ u₀(z)/u₀(z₀) - 1 locally uniformly on U₀ as n→∞.
-/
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
  sorry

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

/- Paper 5.3; source/MCWD.pdf.
Boundary components
 Let F = (Uₙ,fₙ)ₙ₌₀^∞ be an essentially thin and non-contracting system of
 holomorphic maps between hyperbolic Riemann surfaces, and assume that all maps fₙ are proper. Then fₙ(∂_- Uₙ) = ∂_-(Uₙ₊₁) and fₙ(∂_+ Uₙ) = ∂_+ Uₙ₊₁ for every n≥ 0.

  If some Uₙ₀ has genus zero, then Uₙ has genus zero for n ≥ n₀,
  and the lower and upper end sets are disjoint at every time n ≥ 0.
-/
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
  sorry

/-- The filter of non-tangential approach to ζ inside the unit disc, with the specified
Stolz bound C. -/
abbrev stolzApproach (ζ : ℂ) (C : ℝ) : Filter unitDisc :=
  comap Subtype.val (𝓝 ζ) ⊓
    𝓟 {z | ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖)}

/- Paper 5.4; source/MCWD.pdf.
Positive boundaries

    Let F = (Uₙ,fₙ)ₙ₌₀^∞ be an essentially thin and non-contracting system of
 holomorphic maps between hyperbolic Riemann surfaces.
 Then every Uₙ has positive boundary.

 In particular, if n≥ 0 and
 πₙ: 𝔻→ Uₙ is a universal covering
 map, then for almost every α∈∂ 𝔻, πₙ(z) tends to an end of
 Uₙ as z→ α non-tangentially.
-/
theorem proposition_5_4 (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    (∀ n : ℕ, ∀ q : F.U n, RiemannDynamics.HasGreenFunction q) ∧
      ∀ n : ℕ, ∀ p : DiscCover (F.U n), ∀ᵐ θ : ℝ,
        ∃ e : SurfaceEnd (F.U n), ∀ C : ℝ, 0 ≤ C →
          SurfaceEnd.TendsToEndAlong p.projection (stolzApproach (circleMap 0 1 θ) C) e := by
  sorry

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

/- Paper 5.5; source/MCWD.pdf.
Harmonic measure of boundary components

Let F = (Uₙ,fₙ)ₙ₌₀^∞ be an essentially thin and non-contracting system of
holomorphic maps between hyperbolic Riemann surfaces. Assume all fₙ are proper.
For every n and z ∈ Uₙ, ω_(Uₙ)(z, ∂₊Uₙ ∪ ∂₋Uₙ) = 1.
In the parabolic case, ω_(Uₙ)(z, ∂₋Uₙ) = 1.
In the hyperbolic case, suppose that ω_(Uₙ)(z, ∂₊Uₙ ∩ ∂₋Uₙ) = 0
at some, hence every, z ∈ Uₙ. Then uₙ(z) = ω_(Uₙ)(z, ∂₊Uₙ).
-/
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
  sorry

end MCWDClassificationPalomar
