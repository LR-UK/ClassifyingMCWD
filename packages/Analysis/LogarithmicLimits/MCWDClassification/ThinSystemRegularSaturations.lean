module
public import MCWDClassification.ThinSystemOrbitRegularNeighborhoods
public import MCWDClassification.CanonicalCompactOrbitSaturations
public import MCWDClassification.DescendedCoordinateDynamics

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The actual thin system supplies harmonic coordinates whose late compact
whole-leaf unions lie in regular neighbourhoods with connected level slices. -/
theorem exists_regular_compact_orbit_saturations_with_canonical_model
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      Nonempty (AnnularCoordinateData P G H c) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n, IsOpenMap (u n)) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ n, ∃ x y, u n x ≠ u n y) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      (∀ n x y, y ∈ (D n).leaf x → u n y = u n x) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hmodel, hneigh⟩ :=
    P.exists_descended_coordinates_with_orbit_regular_neighborhoods_with_model hF hthin
  have hconst : ∀ n x y, y ∈ (D n).leaf x → u n y = u n x := by
    intro n x y hy
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    rw [hD n a] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    rw [hu, hu]
    exact levelComponent_subset (fun v => (c (G n v)).im) a hb
  obtain ⟨hrec, hn, hdist⟩ := P.descended_coordinate_dynamics G hG H hg c hi ht hf
    hhol hnon (fun n => u n) hu
  refine ⟨G, H, c, u, D, hmodel, hc, hu, ⟨hG, hg, hi, ht, hf, hD⟩, ?_, ?_, hrec, hn, hdist, hconst, ?_⟩
  · intro n
    exact mharmonicOn_of_cover_imaginary_descent (P.cover n) (c ∘ G n)
      (hhol n) (u n) (hu n)
  · intro n
    exact descended_imaginary_coordinate_isOpenMap (P.cover n) (c ∘ G n)
      (hhol n) (hnon n) (u n) (hu n)
  · intro K hK
    have hcompact := P.eventually_compact_admissible_orbit_saturation
      hF hthin G H c D hG hg hi ht hf hD K hK
    filter_upwards [hcompact, hneigh K hK] with n hcomp hn
    obtain ⟨W, hW, hleaves, hfibres, hregular⟩ := hn
    refine ⟨hcomp, W, hW, ?_, ?_, hfibres, hregular⟩
    · rintro y ⟨x, ⟨a, ha, rfl⟩, hy⟩
      rw [(hleaves a ha).1] at hy
      exact (hleaves a ha).2.2 hy
    · intro x hx
      exact ⟨(hleaves x hx).1, (hleaves x hx).2.1⟩

theorem exists_regular_compact_orbit_saturations_with_model
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      Nonempty (AnnularCoordinateData P G H c) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n, IsOpenMap (u n)) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ n, ∃ x y, u n x ≠ u n y) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      (∀ n x y, y ∈ (D n).leaf x → u n y = u n x) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, u, D, hmodel, hc, hu, hcanonical, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  exact ⟨G, H, c, u, D, hmodel, hc, hu, hh, ho, hrec, hn, hd, hconst, hbands⟩


theorem exists_regular_compact_orbit_saturations
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n, IsOpenMap (u n)) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ n, ∃ x y, u n x ≠ u n y) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      (∀ n x y, y ∈ (D n).leaf x → u n y = u n x) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, u, D, _, _, _, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_model hF hthin
  exact ⟨u, D, hh, ho, hrec, hn, hd, hconst, hbands⟩

end MCWDClassification.PreferredDiscLift
