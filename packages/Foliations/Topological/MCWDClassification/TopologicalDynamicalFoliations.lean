module
public import MCWDClassification.Sections.Section04DynamicalFoliations
public import MCWDClassification.HarmonicTopologicalConversion
public import MCWDClassification.DiscProjectedLeafPaths
/-! # Dynamical distance criteria for the constructed topological foliations

Source: source/MCWD.pdf, Section 4. The existing coordinate construction,
covering projections and proof of independence are retained. Path-connectedness
and pointed pronged charts identify the same canonical leaves; harmonicity
is stated separately from the topological foliation structure.
-/
@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
theorem topological_dynamical_foliations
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
    ∃ (φ : unitDisc → ℂ) (C L : ∀ n, TopologicalSingularFoliation (F.U n)),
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
      hφ, hinj, htrans, hfull, hC, hL, hbeh⟩ :=
    theorem_4_6 F z P hF hthin
  have hhol (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a => φ (G n a)) :=
    hφ.comp (hG n).1
  have hnon (n : ℕ) : ¬ ∃ c : ℂ, ∀ a, φ (G n a) = c :=
    coordinate_comp_nonconstant φ hinj (G n) (hG n).2.2.1
  have hpC (n : ℕ) (x : F.U n) : IsPathConnected ((C n).leaf x) := by
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    rw [hC n a]
    exact (disc_holomorphic_imaginary_level_isPathConnected _ (hhol n) (hnon n) a).image
      (P.cover n).holomorphic.continuous
  have hpL (n : ℕ) (x : F.U n) : IsPathConnected ((L n).leaf x) :=
    projected_real_level_leaves_isPathConnected (P.cover n) _ (hhol n) (hnon n)
      (L n).leaf (hL n) x
  refine ⟨G, H, hG, ht, hg, φ,
    (fun n => (C n).toTopological (hpC n)),
    (fun n => (L n).toTopological (hpL n)),
    hφ, hinj, htrans, hfull, hC, hL, ?_, hbeh⟩
  intro n
  exact ⟨(C n).toTopological_isHarmonic (hpC n),
    (L n).toTopological_isHarmonic (hpL n)⟩

end MCWDClassification
