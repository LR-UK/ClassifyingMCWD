module
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.CompactConnectedCoverNeighborhood
public import MCWDClassification.NestedCoordinateMargins
public import MCWDClassification.CoordinateBandInterior
public import MCWDClassification.SystemOpenMaps

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- Actual late harmonic bands enclosing a compact orbit set, with strict
inner coordinate margins and regularity on the entire whole-leaf band. -/
theorem exists_regular_enclosing_orbit_bands
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n, IsOpenMap (u n)) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ n, ∃ x y, u n x ≠ u n y) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty → ∀ᶠ n in atTop,
        ∃ (A W : Set (F.U n)) (l a b r : ℝ),
          IsCompact A ∧ IsOpen W ∧ l < a ∧ a ≤ b ∧ b < r ∧
          A = W ∩ (u n) ⁻¹' Icc l r ∧
          (fun x => F.orbit x n) '' K ⊆ A ∧
          (∀ x ∈ K, a ≤ u n (F.orbit x n) ∧ u n (F.orbit x n) ≤ b) ∧
          (∀ x ∈ A, levelComponent (u n) x ⊆ A) ∧
          ∀ x ∈ A,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨u, D, hh, hopen, hrec, hn, hdist, hconst, hsaturations⟩ :=
    P.exists_regular_compact_orbit_saturations hF hthin
  refine ⟨u, hh, hopen, hrec, hn, hdist, ?_⟩
  intro K hK hne
  obtain ⟨L, hL, hLc, hKL⟩ := exists_compact_connected_cover_neighborhood (P.cover 0) K hK
  filter_upwards [hsaturations L hL] with n hn
  obtain ⟨hA, W, hW, hAW, hleaves, hfibres, hregular⟩ := hn
  let f : F.U 0 → F.U n := fun x => F.orbit x n
  have hfc : Continuous f := F.continuous_orbit n
  have hfo : IsOpenMap f := P.orbit_isOpenMap n
  have hi : f '' K ⊆ interior (f '' L) :=
    (image_mono hKL).trans (interior_maximal (image_mono interior_subset)
      (hfo _ isOpen_interior))
  obtain ⟨l, a, b, r, hla, hab, hbr, him, hbounds⟩ :=
    exists_nested_coordinate_margins (u n) (u n).continuous (hopen n)
      (f '' K) (f '' L) (hK.image hfc) (hne.image f) (hL.image hfc)
      (hLc.image f hfc.continuousOn) hi
  have hlr : l < r := lt_trans hla (lt_of_le_of_lt hab hbr)
  have hleaf : ∀ x ∈ f '' L, (D n).leaf x = levelComponent (u n) x := by
    rintro x ⟨y, hy, rfl⟩
    exact (hleaves y hy).1
  have hband := (saturation_coordinate_band_interior_and_closure (D n) (u n)
    (u n).continuous (hopen n) (f '' L) W hW hAW hA.isClosed
    hleaf hfibres hlr him).1
  refine ⟨(D n).saturation (f '' L), W, l, a, b, r,
    hA, hW, hla, hab, hbr, hband, ?_, ?_, ?_, ?_⟩
  · exact (image_mono (hKL.trans interior_subset)).trans ((D n).subset_saturation _)
  · intro x hx
    exact hbounds (f x) (mem_image_of_mem f hx)
  · rintro x ⟨y, hy, hxy⟩ v hv
    refine ⟨y, hy, ?_⟩
    rw [hleaf y hy] at hxy ⊢
    rw [levelComponent_eq_of_mem (u n) hxy]
    exact hv
  · intro x hx
    exact hregular x (hAW hx)

end MCWDClassification.PreferredDiscLift
