module
public import MCWDClassification.ProperGenusZeroSystemConsequences
public import MCWDClassification.ProperHolomorphicEndLimits
public import MCWDClassification.Sections.Section05Harmonic

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- Proposition5.3: the positive normalised harmonic sequence of5.1 has
both end-boundary image identities on every surface. Genus zero at one time persists
forwards, and lower and upper end boundaries are disjoint at every time.
Both finite upper value1 and infinite upper value are recorded, so the
appropriate hyperbolic/parabolic alternative from5.1 is directly available. -/
theorem theorem_5_3
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ (z : F.U 0) (P : PreferredDiscLift F z) (H : ClosedSubgroup DiscAut),
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (u : ∀ n, C(F.U n, ℝ)) (C : ∀ n, SingularAnalyticFoliation (F.U n)),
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
      (∀ n (l : Filter ℝ),
        (fun e : SurfaceEnd (F.U n) => e.map (F.map n) (hp n)) ''
          {e | e.HasCurveLimit (u n) l} =
          {e | e.HasCurveLimit (u (n + 1)) l}) ∧
      (∀ n₀, SurfaceGenusZero (F.U n₀) →
        (∀ n ≥ n₀, SurfaceGenusZero (F.U n)) ∧ ∀ n,
        Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
          {e | e.HasCurveLimit (u n) (𝓝 1)} ∧
        Disjoint {e : SurfaceEnd (F.U n) | e.HasCurveLimit (u n) (𝓝 0)}
          {e | e.HasCurveLimit (u n) atTop}) := by
  obtain ⟨z, P, H, hH, u, C, hu, hdist, _, hrange, _⟩ := theorem_5_1 F hF hthin
  refine ⟨z, P, H, hH, u, C, hu, hdist, hrange, ?_, ?_⟩
  · intro n l
    exact P.image_curveLimit_boundary n (hp n) (u n) (u (n + 1)) (hu n).2.2.1 l
  · intro n₀ hgenus
    exact P.end_boundaries_disjoint_of_genusZero_at_one_time
      hF hthin hp (fun k => u k) hdist (fun n => (hu n).2.2.1) n₀ hgenus

end MCWDClassification

