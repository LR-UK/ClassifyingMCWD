module
public import MCWDClassification.Section5HarmonicBoundaryMasses
public import MCWDClassification.Sections.Section05Harmonic

@[expose] public section
open Set Filter AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ENNReal
namespace MCWDClassification

/-- Theorem 5.5: genus-independent full measure, and the hyperbolic upper-end
formula under a harmonic-null intersection at one base point. -/
theorem theorem_5_5
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ (z : F.U 0) (P : PreferredDiscLift F z) (H : ClosedSubgroup DiscAut),
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
    ∃ (u : (n : ℕ) → C(F.U n, ℝ)) (C : (n : ℕ) → SingularAnalyticFoliation (F.U n)),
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
          (∀ a : unitDisc, MCWDClassification.DiscCover.endEventMass p a
            ({e | e.HasCurveLimit (u n) (𝓝 0)} ∪
             {e | e.HasCurveLimit (u n) (𝓝 1)}) = 1) ∧
          ((∃ a₀ : unitDisc, MCWDClassification.DiscCover.endEventMass p a₀
              ({e | e.HasCurveLimit (u n) (𝓝 0)} ∩
               {e | e.HasCurveLimit (u n) (𝓝 1)}) = 0) →
            (∀ a : unitDisc, MCWDClassification.DiscCover.endEventMass p a
              ({e | e.HasCurveLimit (u n) (𝓝 0)} ∩
               {e | e.HasCurveLimit (u n) (𝓝 1)}) = 0) ∧
            (∀ a : unitDisc, u n (p.projection a) =
              (MCWDClassification.DiscCover.endEventMass p a
                {e | e.HasCurveLimit (u n) (𝓝 1)}).toReal))) ∧
      (((⋃ n, range (u n)) = Ioi (0 : ℝ)) →
        ∀ n (p : DiscCover (F.U n)) (a : unitDisc),
          MCWDClassification.DiscCover.endEventMass p a
            ({e | e.HasCurveLimit (u n) (𝓝 0)} ∪
             {e | e.HasCurveLimit (u n) atTop}) = 1 ∧
          MCWDClassification.DiscCover.endEventMass p a {e | e.HasCurveLimit (u n) (𝓝 0)} = 1) := by
  obtain ⟨z, P, H, hg, u, C, hu, hdist, _hcontract, hrange, _huniq⟩ :=
    MCWDClassification.theorem_5_1 F hF hthin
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

end MCWDClassification
