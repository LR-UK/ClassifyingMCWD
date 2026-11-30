module
public import MCWDClassification.TwoFoliationSequences
public import MCWDClassification.FoliationChoiceIndependence
public import MCWDClassification.Sections.Section04Homomorphisms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The two foliation sequences and their forward leaf maps, constructed
from the system rather than supplied limit-group or coordinate data.
Whole-leaf image equality is not asserted here. -/
theorem exists_two_foliation_sequences
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : ∀ n, discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : ∀ n, SingularAnalyticFoliation (F.U n)),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      ∀ n,
        (∀ a, (C n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x))) := by
  obtain ⟨G, H, ψ, Ψ, hG, ht, hg, hfree, hψ, hΨ, hr, hd, hz, hm, he⟩ :=
    lemma_4_3 F z P hF
  have hn : ¬ DiscreteTopology H := fun hh => (hd.mp hh) hthin
  have hmodel : ∃ Ω : Set ℂ, ConformallyConjugateToTranslations H Ω := by
    rcases hm hn with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, hh⟩
    · exact ⟨translationStrip height, hh⟩
  obtain ⟨Ω, hΩ⟩ := hmodel
  refine ⟨G, H, Ψ, hG, ht, hg, hΨ, ?_⟩
  exact exists_two_foliation_sequences_of_limit_data F z P H Ω hΩ G
    (fun n => (hG n).1) (fun n => (hG n).2.2.1) Ψ hΨ
    (fun n a => congrFun (hG n).2.2.2.2 a)

end MCWDClassification

