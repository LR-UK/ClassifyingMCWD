module
public import MCWDClassification.ThinSystemExactAnnuli
public import MCWDClassification.Sections.Section04Foliations
public import MCWDClassification.HarmonicTopologicalConversion
public import MCWDClassification.DiscProjectedLeafPaths
/-! # Closed orbit annuli and their harmonic pronged foliation

Source: source/MCWD.pdf, Theorem 4.7. The existing compact-band and covering
construction is retained. The same leaves are path-connected and satisfy
the pointed pronged charts; harmonicity is stated separately.
-/
@[expose] public section
open Set Function Filter TopologicalSpace AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification
def TopologicalSingularFoliation.saturation {M : Type*} [TopologicalSpace M]
    (D : TopologicalSingularFoliation M) (K : Set M) : Set M :=
  {y | ∃ x ∈ K, y ∈ D.leaf x}
theorem topological_orbit_annuli
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (D : (n : ℕ) → TopologicalSingularFoliation (F.U n)) (N : ℕ),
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
              ContainsEssentialLoop ((D (n + N)).leaf (F.orbit x (n + N)))) ∧
            ContainsEssentialLoop ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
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
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by

  obtain ⟨G, H, c, _u, D, N, hc, hcanonical, _hh, _hr, _hconst, _hd, hannuli⟩ :=
    P.exists_exact_orbit_annuli hF hthin
  obtain ⟨J, _H', _Ψ, hJ, _ht, _hg, _hΨ, _φ, _C, _L, _Cu, _Lu, _hrest⟩ :=
    theorem_4_5 F z P hF hthin
  have hGJ (n : ℕ) : G n = J n := by
    funext a
    exact tendsto_nhds_unique
      ((hcanonical.1 n).tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
      ((hJ n).2.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
  have hhol (n : ℕ) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a => c (G n a)) := by
    rw [hGJ n]
    exact hc.comp (hJ n).1
  have hnon (n : ℕ) : ¬ ∃ v : ℂ, ∀ a, c (G n a) = v := by
    rw [hGJ n]
    exact coordinate_comp_nonconstant c hcanonical.2.2.1 (J n) (hJ n).2.2.1
  have hpD (n : ℕ) (x : F.U n) : IsPathConnected ((D n).leaf x) := by
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    rw [hcanonical.2.2.2.2.2 n a]
    exact (disc_holomorphic_imaginary_level_isPathConnected _ (hhol n) (hnon n) a).image
      (P.cover n).holomorphic.continuous
  refine ⟨G, H, c, (fun n => (D n).toTopological (hpD n)), N, hc, ?_, hcanonical, ?_⟩
  · exact fun n => (D n).toTopological_isHarmonic (hpD n)
  · exact hannuli

end MCWDClassification
