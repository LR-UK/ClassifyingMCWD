module
public import MCWDClassification.HarmonicConstructionAssembly
public import MCWDClassification.LimitGroupGeometry
public import MCWDClassification.CommutingGroupClassification

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The harmonic construction for an essentially thin, infinitesimally
noncontracting system, reduced only to commutativity of its geometric limit
deck group. This explicit unresolved input is the classification step of the
paper; this theorem is not the unconditional numbered Theorem 5.1. -/
theorem exists_normalized_harmonic_sequence_of_limit_commute
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hc : ∀ H : ClosedSubgroup DiscAut,
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H →
      ∀ e f : H, Commute e.val f.val) :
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
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    L.exists_limit_group_geometry hF
  have hn : ¬ DiscreteTopology H := by
    intro hd
    exact (hthick.mp hd) hthin
  have hmodels := commuting_nondiscrete_free_group_translation_classification H
    (fun e he a => L.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a) (hc H hg) hn
  refine ⟨H, hg, ?_⟩
  exact exists_normalized_contracting_harmonic_sequence F z L H hmodels hg G
    (fun n => (hG n).1) (fun n => (hG n).2.2.1)
    (fun n => (hG n).2.2.2.1) ht Ψ hΨ
    (fun n x => congrFun (hG n).2.2.2.2 x)

end MCWDClassification
