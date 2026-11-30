module
public import MCWDClassification.LeafClassificationSystemReduction
public import MCWDClassification.HarmonicSystemReduction
public import MCWDClassification.ThinLimitCommutation

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The constructed leaf-distance classification for thin noncontracting systems,
with limit-group commutativity supplied by the proved geometric-limit theorem. -/
theorem exists_leaf_distance_classification
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ C L : ∀ n, SingularAnalyticFoliation (F.U n),
    ∀ x y : F.U 0, (∀ n, F.orbit x n ≠ F.orbit y n) →
    (Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) ∧
    (F.InfinitesimallyEventuallyIsometric →
      ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
        ∀ᶠ n in atTop, F.orbit y n ∈ (L n).leaf (F.orbit x n))) ∧
    ((¬ ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n)) →
      0 < F.orbitDistanceLimit x y ∧
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 (F.orbitDistanceLimit x y))) := by
  exact exists_leaf_distance_classification_of_limit_commute F z P hF hthin
    (fun H hg => P.limit_commute_of_essentiallyThin hF hthin H hg)

/-- The normalized positive harmonic sequence, its range and affine uniqueness,
with no additional assumption about the geometric limit group's commutativity. -/
theorem exists_normalized_harmonic_sequence
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ H : ClosedSubgroup DiscAut,
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H ∧
    ∃ (u : ∀ n, C(F.U n, ℝ)) (C : ∀ n, SingularAnalyticFoliation (F.U n)),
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
      ∀ v : ∀ n, F.U n → ℝ,
        (∀ n, RiemannDynamics.MHarmonicOn (v n) univ) →
        (∀ n x, v n x = v (n + 1) (F.map n x)) →
        ((∀ n x, levelComponent (u n : F.U n → ℝ) x = levelComponent (v n) x) ↔
          ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b) := by
  exact exists_normalized_harmonic_sequence_of_limit_commute F z L hF hthin
    (fun H hg => L.limit_commute_of_essentiallyThin hF hthin H hg)

end MCWDClassification
