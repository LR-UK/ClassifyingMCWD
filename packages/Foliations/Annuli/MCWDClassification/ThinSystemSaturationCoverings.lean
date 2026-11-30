module
public import MCWDClassification.SurfaceRegularBandCovering
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.CompactRegularLeafImage
public import MCWDClassification.CoordinateBandInterior

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- A consumer of the regular-band construction: the same chosen
coordinates and foliations give whole-band coverings, without making a
second existential choice of either. -/
theorem compact_orbit_saturations_coverings
    (F : HyperbolicSystem) (u : ∀ n, C(F.U n, ℝ))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (ho : ∀ n, IsOpenMap (u n))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hbands : ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∀ K : Set (F.U 0), IsCompact K → ∀ l r : ℝ, l < r →
        (u 0) '' K = Icc l r → ∀ᶠ n in atTop,
          ∃ hmap : MapsTo (F.map n)
              ((D n).saturation ((fun x => F.orbit x n) '' K))
              ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K)),
            IsCoveringMap (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K))) ∧
            Surjective (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K))) := by
  intro K hK l r hlr hKi
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  have himage (n : ℕ) : (u n) '' ((fun x => F.orbit x n) '' K) = Icc l r := by
    rw [image_image]
    simpa only [hvalue] using hKi
  filter_upwards [hbands K hK, (tendsto_add_atTop_nat 1).eventually (hbands K hK)]
    with n h₀ h₁
  obtain ⟨hc₀, W₀, hW₀, hAW₀, hl₀, hf₀, hr₀⟩ := h₀
  obtain ⟨hc₁, W₁, hW₁, hAW₁, hl₁, hf₁, hr₁⟩ := h₁
  let S₀ := (D n).saturation ((fun x => F.orbit x n) '' K)
  let S₁ := (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K)
  have hleafimage : ∀ a ∈ K,
      F.map n '' (D n).leaf (F.orbit a n) = (D (n + 1)).leaf (F.orbit a (n + 1)) := by
    intro a ha
    rw [(hl₀ a ha).1, (hl₁ a ha).1, F.orbit_succ]
    apply image_compact_regular_levelComponent (F.map n) (F.holomorphic n)
      (u n) (u (n + 1)) (hrec n) (F.orbit a n)
    · apply hc₀.of_isClosed_subset (isClosed_levelComponent (u n) (u n).continuous _)
      intro x hx
      exact ⟨F.orbit a n, mem_image_of_mem _ ha, (hl₀ a ha).1.symm ▸ hx⟩
    · intro x hx
      exact hh (n + 1) _ (mem_univ _)
    · intro x hx
      exact hr₀ x (hAW₀ ⟨F.orbit a n, mem_image_of_mem _ ha, (hl₀ a ha).1.symm ▸ hx⟩)
  have hmap : MapsTo (F.map n) S₀ S₁ := by
    rintro x ⟨b, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨F.orbit a (n + 1), mem_image_of_mem _ ha,
      hleafimage a ha ▸ mem_image_of_mem (F.map n) hx⟩
  have honto : Surjective (fun x : S₀ => (⟨F.map n x, hmap x.property⟩ : S₁)) := by
    rintro ⟨y, b, ⟨a, ha, rfl⟩, hy⟩
    rw [← hleafimage a ha] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, F.orbit a n, mem_image_of_mem _ ha, hx⟩, Subtype.ext hxy⟩
  have hshape₀ : S₀ = W₀ ∩ (u n) ⁻¹' Icc l r :=
    (saturation_coordinate_band_interior_and_closure (D n) (u n) (u n).continuous
      (ho n) _ W₀ hW₀ hAW₀ hc₀.isClosed (by
        rintro x ⟨a, ha, rfl⟩; exact (hl₀ a ha).1) hf₀ hlr (himage n)).1
  have hshape₁ : S₁ = W₁ ∩ (u (n + 1)) ⁻¹' Icc l r :=
    (saturation_coordinate_band_interior_and_closure (D (n + 1)) (u (n + 1))
      (u (n + 1)).continuous (ho (n + 1)) _ W₁ hW₁ hAW₁ hc₁.isClosed (by
        rintro x ⟨a, ha, rfl⟩; exact (hl₁ a ha).1) hf₁ hlr (himage (n + 1))).1
  refine ⟨hmap, ?_, honto⟩
  apply isCoveringMap_compact_regular_surface_band (F.map n) (F.holomorphic n)
    (u n) (u (n + 1)) (hrec n) (Icc l r) S₀ W₀ S₁ W₁
    (hshape₀.trans (inter_comm _ _)) (hshape₁.trans (inter_comm _ _)) hW₀ hW₁ hc₀ hmap
  · intro x hx
    exact hh (n + 1) _ (mem_univ _)
  · intro x hx
    exact hr₀ x (hAW₀ hx)

theorem exists_compact_orbit_saturations_with_coverings
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ l r : ℝ, l < r →
        (u 0) '' K = Icc l r → ∀ᶠ n in atTop,
          ∃ hmap : MapsTo (F.map n)
              ((D n).saturation ((fun x => F.orbit x n) '' K))
              ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K)),
            IsCoveringMap (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K))) ∧
            Surjective (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K))) := by
  obtain ⟨u, D, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations hF hthin
  exact ⟨u, D, hh, hrec, compact_orbit_saturations_coverings F u D hh ho hrec hbands⟩

end MCWDClassification.PreferredDiscLift
