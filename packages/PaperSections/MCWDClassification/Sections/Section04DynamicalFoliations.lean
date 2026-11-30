module
public import MCWDClassification.IdentifiedLeafSystemConstruction

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Theorem 4.6, original lines 839--849, with the author-corrected surface
transverse foliation and distance arguments. The preceding limit data and
foliations are constructed and identified by their projected level components.
For distinct orbits, an eventually constant distance is positive. -/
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
    ∃ (φ : unitDisc → ℂ) (C L : ∀ n, SingularAnalyticFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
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
  exact exists_identified_leaf_distance_classification F z P hF hthin

end MCWDClassification

