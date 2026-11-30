module
public import DefinitionSections.SurfaceConformalModels
public import DefinitionSections.Foliations
public import MCWDClassification.Readable.TopologicalFoliationTheorems
public import MCWDClassification.TopologicalTwoFoliations
public import MCWDClassification.TopologicalDynamicalFoliations
public import MCWDClassification.TopologicalOrbitAnnuli
public import MCWDClassification.ReadableAnnulusModelConversion
/-! # Section 4 statements with the common singular-foliation definition

Source: source/MCWD.pdf, Theorems 4.5–4.7. This module converts only the
representation of the canonical leaves. Harmonicity is a separate conclusion;
the limit maps, coordinate comparison, distance classification and exact
annulus construction use the existing proofs.
-/
@[expose] public section
open Set Function Filter TopologicalSpace MCWDClassification AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassificationPalomar.TopologicalImplementation

theorem sectionFourFoliations
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : (n : ℕ) → discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : (n : ℕ) → SingularFoliation (F.U n))
      (Cu Lu : ℕ → SingularFoliation unitDisc),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic ∧
        (Cu n).IsHarmonic ∧ (Lu n).IsHarmonic) ∧
      (∀ n,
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
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x)))) ∧
      ∀ (w : F.U 0) (Q : PreferredDiscLift F w)
        (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
        (ψ : unitDisc → ℂ) (D K : (n : ℕ) → SingularFoliation (F.U n)),
        (∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate Q.map k n) (J k) atTop) →
        EventuallyGeometricallyConverges
          (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ → Injective ψ →
        (∀ γ : B, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ t : ℝ, ∃ γ : B, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ n a, (D n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).im) a) →
        (∀ n a, (K n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).re) a) →
        ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by

  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, Cu, Lu,
      hφ, hinj, htrans, hfull, hH, hfol, hind⟩ :=
    MCWDClassification.topological_foliation_sequences F z P hF hthin
  refine ⟨G, H, Ψ, hG, ht, hg, hΨ, φ,
    (fun n => fromSurfaceSingularFoliation (C n)),
    (fun n => fromSurfaceSingularFoliation (L n)),
    (fun n => fromSurfaceSingularFoliation (Cu n)),
    (fun n => fromSurfaceSingularFoliation (Lu n)),
    hφ, hinj, htrans, hfull, ?_, hfol, ?_⟩
  · intro n
    exact ⟨fromSurface_isHarmonic _ (hH n).1,
      fromSurface_isHarmonic _ (hH n).2.1,
      fromSurface_isHarmonic _ (hH n).2.2.1,
      fromSurface_isHarmonic _ (hH n).2.2.2⟩
  · intro w Q J B ψ D K hJ hB hψ hiψ htψ hfψ hD hK
    exact hind w Q J B ψ (fun n => toSurfaceSingularFoliation (D n))
      (fun n => toSurfaceSingularFoliation (K n)) hJ hB hψ hiψ htψ hfψ hD hK

theorem sectionFourDynamicalFoliations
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
    ∃ (φ : unitDisc → ℂ) (C L : (n : ℕ) → SingularFoliation (F.U n)),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
    (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
    (∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
    (∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
    (∀ n, (C n).IsHarmonic ∧ (L n).IsHarmonic) ∧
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

  obtain ⟨G, H, hG, ht, hg, φ, C, L,
      hφ, hinj, htrans, hfull, hC, hL, hH, hbeh⟩ :=
    MCWDClassification.topological_dynamical_foliations F z P hF hthin
  refine ⟨G, H, hG, ht, hg, φ,
    (fun n => fromSurfaceSingularFoliation (C n)),
    (fun n => fromSurfaceSingularFoliation (L n)),
    hφ, hinj, htrans, hfull, hC, hL, ?_, hbeh⟩
  intro n
  exact ⟨fromSurface_isHarmonic _ (hH n).1,
    fromSurface_isHarmonic _ (hH n).2⟩

theorem sectionFourOrbitAnnuli
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (D : (n : ℕ) → SingularFoliation (F.U n)) (N : ℕ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n, (D n).IsHarmonic) ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (¬ ∃ x : F.U 0, K ⊆ (D 0).leaf x) →
        ∃ B : (n : ℕ) → TopologicalSpace.Opens (F.U (n + N)),
          (∀ᶠ n in atTop,
            (∀ x ∈ K, TauCeti.IsJordanCurve ((D (n + N)).leaf (F.orbit x (n + N))) ∧
              homotopicallyNontrivialSubset ((D (n + N)).leaf (F.orbit x (n + N)))) ∧
            homotopicallyNontrivialSubset ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
              (((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ≃ₜ
                {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
            interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) = B n ∧
            (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
              closure (B n : Set (F.U (n + N))) ∧
            ∃ hmap : MapsTo (F.map (n + N))
                ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K))
                ((D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)),
              IsCoveringMap (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K))) ∧
              Surjective (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)))) ∧
          Tendsto (fun n => surfaceAnnulusModulus (B n)) atTop (𝓝 ⊤) := by

  obtain ⟨G, H, c, D, N, hc, hH, hcanonical, hannuli⟩ :=
    MCWDClassification.topological_orbit_annuli P hF hthin
  refine ⟨G, H, c, (fun n => fromSurfaceSingularFoliation (D n)), N,
    hc, (fun n => fromSurface_isHarmonic _ (hH n)), hcanonical, ?_⟩
  intro K hK hc hleaf
  obtain ⟨B, hB, hm⟩ := hannuli K hK hc hleaf
  exact ⟨B, hB, tendsto_nhds_top_mono' hm
    (fun _ => conformalAnnulusModulus_le_annulusModulus)⟩

end MCWDClassificationPalomar.TopologicalImplementation
