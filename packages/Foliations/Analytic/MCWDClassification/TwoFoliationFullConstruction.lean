module
public import MCWDClassification.TwoFoliationSystemConstruction
public import MCWDClassification.ChosenFoliationDescent

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The system-level construction retains the same two upstairs and downstairs
foliation families, their exact deck invariance, projection and coordinate
formulas, and forward leaf maps. -/
theorem exists_two_foliation_sequences_with_descent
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
      (C L : ∀ n, SingularAnalyticFoliation (F.U n))
      (Cu Lu : ℕ → SingularAnalyticFoliation unitDisc),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      ∀ n,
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
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x))) := by
  classical
  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, hφ, hinj, htrans, hfull, hfol⟩ :=
    exists_two_foliation_sequences F z P hF hthin
  choose Cu Lu hCu hLu hi hpC hpL using fun n =>
    exists_upstairs_foliations_for_projected_coordinates (P.cover n) H φ
      (⟨G n, (hG n).1.continuous⟩ : C(unitDisc, unitDisc)) hφ hinj
      (hG n).1 (hG n).2.2.1 (Ψ n) (hΨ n) htrans (C n) (L n)
      (hfol n).1 (hfol n).2.1
  exact ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, Cu, Lu,
    hφ, hinj, htrans, hfull,
    fun n => ⟨hCu n, hLu n, hi n, hpC n, hpL n, hfol n⟩⟩

end MCWDClassification
