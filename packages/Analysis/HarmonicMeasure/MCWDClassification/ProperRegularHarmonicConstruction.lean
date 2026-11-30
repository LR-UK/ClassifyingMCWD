module
public import MCWDClassification.NormalizedRegularJordanLeaf
public import MCWDClassification.ThinSystemConstructions

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The paper's normalized harmonic construction for a proper thin system,
with compact initial level components and Jordan regular initial leaves. All limit maps, groups and
coordinates are constructed; no leaf compactness is assumed. -/
theorem exists_proper_harmonic_sequence_with_regular_jordan_leaves
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧
        (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        (∃ x y, u n x ≠ u n y)) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ∧
      ((⋃ n, range (u n)) = Ioi (0 : ℝ) ∨ (⋃ n, range (u n)) = Ioo (0 : ℝ) 1) ∧
      (∀ a : F.U 0, IsCompact (levelComponent (u 0) a)) ∧
      ∀ a : F.U 0,
        (∀ x ∈ levelComponent (u 0) a,
          fderiv ℝ ((u 0) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) →
        TauCeti.IsJordanCurve (levelComponent (u 0) a) := by
  obtain ⟨z, s, hs, hz⟩ := hthin
  have hthin : F.EssentiallyThin := ⟨z, s, hs, hz⟩
  obtain ⟨L⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hradius, hthick, hrest⟩ :=
    L.exists_limit_group_geometry hF
  have hn : ¬ DiscreteTopology H := by
    intro hd
    exact (hthick.mp hd) hthin
  have hmodels := commuting_nondiscrete_free_group_translation_classification H
    (fun e he a => L.limit_deck_fixed_point_free H hg e.val e.property
      (fun h => he (Subtype.ext h)) a)
    (L.limit_commute_of_essentiallyThin hF hthin H hg) hn
  have hrec : ∀ n x, G n x = G (n + 1) (L.map n x) :=
    fun n x => congrFun (hG n).2.2.2.2 x
  obtain ⟨u, hu, hrange⟩ : ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ ∧
        (∀ x, 0 < u n x) ∧ (∀ x, u n x = u (n + 1) (F.map n x)) ∧
        ∀ a b, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
          ∃ γ : H, γ.val.val (G n a) = G n b) ∧
      ((⋃ n, range (u n)) = Ioi (0 : ℝ) ∨ (⋃ n, range (u n)) = Ioo (0 : ℝ) 1) := by
    rcases hmodels with hh | ⟨height, hh, hc⟩
    · obtain ⟨u, hu, hr⟩ := exists_halfPlane_harmonic_sequence_normalized
        F z L H hh G (fun n => (hG n).1) ht Ψ hΨ hrec
      exact ⟨u, hu, Or.inl hr⟩
    · obtain ⟨u, hu, hr⟩ := exists_strip_harmonic_sequence_normalized
        F z L H height hh hc G (fun n => (hG n).1) ht Ψ hΨ hrec
      exact ⟨u, hu, Or.inr hr⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, ConformallyConjugateToTranslations H Ω := by
    rcases hmodels with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, hh⟩
  obtain ⟨hnon, hdist, _⟩ := harmonic_sequence_contraction_and_uniqueness
    F z L H Ω hΩ hg G (fun n => (hG n).1) (fun n => (hG n).2.2.1)
    (fun n => (hG n).2.2.2.1) (fun n => u n)
    (fun n => (hu n).1) (fun n => (hu n).2.2.1) (fun n => (hu n).2.2.2)
  refine ⟨u, fun n => ⟨(hu n).1, (hu n).2.1, (hu n).2.2.1, hnon n⟩,
    hdist, hrange, ?_, ?_⟩
  · exact L.isCompact_initial_normalized_level_leaf hF hthin hp G H
      (fun n => (hG n).2.2.2.1) hg u (fun n => (hu n).2.2.1)
      (fun n => (hu n).2.2.2)
  · intro a ha
    exact L.isJordanCurve_initial_regular_normalized_leaf hF hthin hp G H
      (fun n => (hG n).2.2.2.1) hg u (fun n => (hu n).2.2.1)
      (fun n => (hu n).2.2.2) (fun n x => (hu n).1 x (mem_univ x)) a ha

end MCWDClassification
