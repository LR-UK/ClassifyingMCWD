module
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.CompactConnectedCoverNeighborhood
public import MCWDClassification.NestedCoordinateMargins
public import MCWDClassification.CoordinateBandInterior

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- Strict inner coordinate heights put the entire smaller leaf union in
the interior of a closed outer band, not only the original seed points. -/
theorem saturation_subset_interior_of_band
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (D : SingularAnalyticFoliation M) (u : M → ℝ) (hu : Continuous u)
    (ho : IsOpenMap u) (K L W : Set M) (hKL : K ⊆ L)
    (hclosed : IsClosed (D.saturation L)) (hW : IsOpen W)
    (l r : ℝ) (hlr : l < r) (hband : D.saturation L = W ∩ u ⁻¹' Icc l r)
    (hconst : ∀ x ∈ K, ∀ y ∈ D.leaf x, u y = u x)
    (hheight : ∀ x ∈ K, u x ∈ Ioo l r) :
    D.saturation K ⊆ interior (D.saturation L) := by
  have hi := (coordinate_band_interior_and_closure u hu ho _ W hclosed hW hlr hband).1
  rintro y ⟨x, hx, hy⟩
  have hyL : y ∈ D.saturation L := ⟨x, hKL hx, hy⟩
  rw [hi]
  refine ⟨(hband ▸ hyL).1, ?_⟩
  change u y ∈ Ioo l r
  rw [hconst x hx y hy]
  exact hheight x hx

end MCWDClassification
namespace MCWDClassification.PreferredDiscLift

/-- Each compact seed has a compact connected enlargement whose late
saturation contains its whole leaf union strictly in its interior. -/
theorem exists_nested_compact_orbit_saturations
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty →
        ∃ L : Set (F.U 0), IsCompact L ∧ IsConnected L ∧ K ⊆ interior L ∧
          ∀ᶠ n in atTop, IsCompact ((D n).saturation ((fun x => F.orbit x n) '' L)) ∧
            (D n).saturation ((fun x => F.orbit x n) '' K) ⊆
              interior ((D n).saturation ((fun x => F.orbit x n) '' L)) := by
  obtain ⟨u, D, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations hF hthin
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  refine ⟨u, D, hh, hrec, ?_⟩
  intro K hK hne
  obtain ⟨L, hL, hcL, hKL⟩ := exists_compact_connected_cover_neighborhood (P.cover 0) K hK
  obtain ⟨l, a, b, r, hla, hab, hbr, hLi, hbounds⟩ :=
    exists_nested_coordinate_margins (u 0) (u 0).continuous (ho 0) K L hK hne hL hcL hKL
  have hlr : l < r := hla.trans_le (hab.trans hbr.le)
  refine ⟨L, hL, hcL, hKL, ?_⟩
  filter_upwards [hbands L hL] with n hreg
  obtain ⟨hcompact, W, hW, hAW, hleaves, hfibres, hregular⟩ := hreg
  have him : (u n) '' ((fun x => F.orbit x n) '' L) = Icc l r := by
    rw [image_image]
    simpa only [hvalue] using hLi
  have hband := (saturation_coordinate_band_interior_and_closure (D n) (u n)
    (u n).continuous (ho n) _ W hW hAW hcompact.isClosed (by
      rintro x ⟨y, hy, rfl⟩; exact (hleaves y hy).1) hfibres hlr him).1
  refine ⟨hcompact, ?_⟩
  apply saturation_subset_interior_of_band (D n) (u n) (u n).continuous (ho n)
    _ _ W (image_mono (hKL.trans interior_subset)) hcompact.isClosed hW l r hlr hband
  · intro x hx y hy
    exact hconst n x y hy
  · rintro x ⟨y, hy, rfl⟩
    rw [hvalue]
    exact ⟨hla.trans_le (hbounds y hy).1, (hbounds y hy).2.trans_lt hbr⟩

end MCWDClassification.PreferredDiscLift
