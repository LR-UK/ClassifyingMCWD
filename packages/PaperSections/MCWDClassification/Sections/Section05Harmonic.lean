module
public import MCWDClassification.ThinSystemConstructions

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                         
                                                                        
                                                                            -/
theorem theorem_5_1
    (F : HyperbolicSystem)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (z : F.U 0) (L : PreferredDiscLift F z), ∃ H : ClosedSubgroup DiscAut,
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
  obtain ⟨z, s, hs, hz⟩ := hthin
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  exact ⟨z, L, exists_normalized_harmonic_sequence F z L hF ⟨z, s, hs, hz⟩⟩

end MCWDClassification
