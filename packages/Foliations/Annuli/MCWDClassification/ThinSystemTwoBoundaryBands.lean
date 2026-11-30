module
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.CompactConnectedCoverNeighborhood
public import MCWDClassification.NestedCoordinateMargins
public import MCWDClassification.CoordinateBandInterior
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.TwoLeafBandBoundary

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- Actual late harmonic bands enclosing a compact orbit set, with strict
inner coordinate margins, connected slices, and Jordan whole leaves retained. -/
theorem exists_regular_enclosing_orbit_bands_with_slices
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
          (u n) '' A = Icc l r ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          (∀ x ∈ A, TauCeti.IsJordanCurve (levelComponent (u n) x)) ∧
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
    hA, hW, hla, hab, hbr, hband, ?_, ?_, ?_, ?_, hfibres, ?_, ?_⟩
  · exact (image_mono (hKL.trans interior_subset)).trans ((D n).subset_saturation _)
  · intro x hx
    exact hbounds (f x) (mem_image_of_mem f hx)
  · rintro x ⟨y, hy, hxy⟩ v hv
    refine ⟨y, hy, ?_⟩
    rw [hleaf y hy] at hxy ⊢
    rw [levelComponent_eq_of_mem (u n) hxy]
    exact hv
  · rw [(D n).image_saturation_eq (u n) (f '' L)
      (fun x _ y hy => hconst n x y hy)]
    exact him
  · rintro x ⟨y, ⟨w, hw, rfl⟩, hxy⟩
    have hl := hleaves w hw
    have hxlev : x ∈ levelComponent (u n) (f w) := hl.1 ▸ hxy
    have heq : levelComponent (u n) x = (D n).leaf (f w) :=
      (levelComponent_eq_of_mem (u n) hxlev).symm.trans hl.1.symm
    rw [heq]
    exact hl.2
  · intro x hx
    exact hregular x (hAW hx)


/-- The actual late bands contain compact orbit sets in their connected
interiors, are closures of those interiors, and have exactly two disjoint
Jordan leaves as frontier. Annular homeomorphisms are not assumed here. -/
theorem exists_enclosing_orbit_bands_with_two_jordan_boundaries
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty → ∀ᶠ n in atTop,
        ∃ A : Set (F.U n), IsCompact A ∧
          (fun x => F.orbit x n) '' K ⊆ interior A ∧
          IsConnected (interior A) ∧ closure (interior A) = A ∧
          (∀ x ∈ A, fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) ∧
          ∃ x y : F.U n, x ∈ A ∧ y ∈ A ∧
            frontier A = levelComponent (u n) x ∪ levelComponent (u n) y ∧
            Disjoint (levelComponent (u n) x) (levelComponent (u n) y) ∧
            TauCeti.IsJordanCurve (levelComponent (u n) x) ∧
            TauCeti.IsJordanCurve (levelComponent (u n) y) := by
  obtain ⟨u, hh, ho, hr, hn, hd, hbands⟩ :=
    P.exists_regular_enclosing_orbit_bands_with_slices hF hthin
  refine ⟨u, hh, hr, ?_⟩
  intro K hK hne
  filter_upwards [hbands K hK hne] with n hband
  obtain ⟨A, W, l, a, b, r, hA, hW, hla, hab, hbr, hband,
    hKA, hvals, hsat, him, hfibres, hJordan, hregular⟩ := hband
  have hlr : l < r := hla.trans (hab.trans_lt hbr)
  obtain ⟨hconn, hclosure, x, y, hx, hy, hxl, hyr, hfront, hdisj⟩ :=
    whole_leaf_band_connected_interior_and_boundary (u n) (u n).continuous (ho n)
      A W hA.isClosed hW l r hlr hband him hsat hfibres
  refine ⟨A, hA, ?_, hconn, hclosure, hregular,
    x, y, hx, hy, hfront, hdisj, hJordan x hx, hJordan y hy⟩
  rintro v ⟨w, hw, rfl⟩
  rw [(coordinate_band_interior_and_closure (u n) (u n).continuous (ho n)
    A W hA.isClosed hW hlr hband).1]
  have hvA := hKA (mem_image_of_mem (fun x => F.orbit x n) hw)
  have hvW : F.orbit w n ∈ W := ((hband ▸ hvA) : F.orbit w n ∈ W ∩ (u n) ⁻¹' Icc l r).1
  exact ⟨hvW, hla.trans_le (hvals w hw).1, (hvals w hw).2.trans_lt hbr⟩

end MCWDClassification.PreferredDiscLift
