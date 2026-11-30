module
public import MCWDClassification.OpenAbsorbingDiagonal
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.NestedCoordinateMargins

/-! # The annular interiors in the absorbing-annulus construction -/
@[expose] public section
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
namespace MCWDClassification.PreferredDiscLift

/-- The open-annulus presentation of the existing construction for Theorem 1.9.
The closed bands and diagonal choice are those of ThinSystemAbsorbingAnnuli. -/
theorem exists_open_absorbing_annuli
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (A : (n : ℕ) → TopologicalSpace.Opens (F.U n)) (n₀ : ℕ),
      (∀ n ≥ n₀,
        ContainsEssentialLoop (A n : Set (F.U n)) ∧
        IsDoublyConnected (A n) ∧
        MapsTo (F.map n) (A n) (A (n+1)) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => F.map n x)) ∧
        ∀ x ∈ A n,
          deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (A n)) atTop (𝓝 ⊤) ∧
      ∀ Q : Set (F.U 0), IsCompact Q →
        ∀ᶠ n in atTop, MapsTo (fun x => F.orbit x n) Q (A n) := by
  classical
  obtain ⟨G, H, c, u, D, ⟨T⟩, hc, hu, hcanonical, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  obtain ⟨L, hL, _, hLz⟩ := exists_compact_connected_cover_neighborhood
    (P.cover 0) {z} (isCompact_singleton : IsCompact ({z} : Set (F.U 0)))
  obtain ⟨K, hKm, hK, hseed, hex⟩ :=
    exists_compact_connected_cover_exhaustion (P.cover 0) L hL
  have hint (k : ℕ) : (interior (K k)).Nonempty := by
    refine ⟨z, interior_mono (hseed.trans (hKm (Nat.zero_le k))) (hLz (mem_singleton z))⟩
  let B : ∀ (_k : ℕ) n, TopologicalSpace.Opens (F.U n) := fun k n =>
    ⟨interior ((D n).saturation ((fun x => F.orbit x n) '' K k)), isOpen_interior⟩
  have hdata (k : ℕ) :
      (∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K k)) ∧
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
          (((D n).saturation ((fun x => F.orbit x n) '' K k)) ≃ₜ
            {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
        interior ((D n).saturation ((fun x => F.orbit x n) '' K k)) = B k n ∧
        (D n).saturation ((fun x => F.orbit x n) '' K k) = closure (B k n : Set (F.U n)) ∧
        MapsTo (F.map n)
          ((D n).saturation ((fun x => F.orbit x n) '' K k))
          ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K k)) ∧
        ∀ x ∈ (D n).saturation ((fun x => F.orbit x n) '' K k),
          deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (B k n)) atTop (𝓝 ⊤) := by
    obtain ⟨W, hW, hmod⟩ := T.annular_interiors_of_regular_orbit_bands
      hc u D hu ho hrec hconst hbands (K k) (hK k).1 (hK k).2 (hint k)
    have hclosed := T.closed_round_models_of_regular_orbit_bands
      hc u D hu ho hrec hconst hbands (K k) (hK k).1 (hK k).2 (hint k)
    let l := sInf ((u 0) '' K k)
    let r := sSup ((u 0) '' K k)
    have himage : (u 0) '' K k = Icc l r :=
      eq_Icc_of_connected_compact ((hK k).2.image (u 0) (u 0).continuous.continuousOn)
        ((hK k).1.image (u 0).continuous)
    obtain ⟨x, hx⟩ := hint k
    have hxi : u 0 x ∈ interior ((u 0) '' K k) :=
      (ho 0).image_interior_subset (K k) (mem_image_of_mem (u 0) hx)
    rw [himage, interior_Icc] at hxi
    have hcover := compact_orbit_saturations_coverings F u D hh ho hrec hbands
      (K k) (hK k).1 l r (hxi.1.trans hxi.2) himage
    have heq : ∀ᶠ n in atTop, B k (n + T.cutoff) = W n :=
      hW.mono (fun n hn => SetLike.coe_injective hn.2.1)
    refine ⟨?_, (tendsto_add_atTop_iff_nat T.cutoff).mp ?_⟩
    · rw [← map_add_atTop_eq_nat T.cutoff, eventually_map]
      filter_upwards [hW, hclosed, heq,
        (tendsto_add_atTop_nat T.cutoff).eventually hcover,
        (tendsto_add_atTop_nat T.cutoff).eventually (hbands (K k) (hK k).1)]
        with n hWn hcl hEq hcov hreg
      obtain ⟨hcomp, Z, hZo, hAZ, hleaf, hfib, hregular⟩ := hreg
      refine ⟨hcomp, hcl, rfl, ?_, hcov.choose, ?_⟩
      · rw [hEq]
        exact hWn.2.2.1
      · intro x hx
        exact (surface_regular_level_recurrence (F.map (n + T.cutoff))
          (F.holomorphic (n + T.cutoff)) (u (n + T.cutoff)) (u (n + T.cutoff + 1))
          (hrec (n + T.cutoff)) x (hh (n + T.cutoff + 1) _ (mem_univ _))
          (hregular x (hAZ hx))).1
    · exact hmod.congr' (heq.mono (fun n hn =>
        congrArg (fun U : TopologicalSpace.Opens (F.U (n + T.cutoff)) => conformalAnnulusModulus U)
          hn.symm))
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  have hmodels (k : ℕ) : ∀ᶠ n in atTop,
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ HasConformalRoundAnnulusModel (B k n) r := by
    obtain ⟨W,hW,_⟩ := T.annular_interiors_of_regular_orbit_bands
      hc u D hu ho hrec hconst hbands (K k) (hK k).1 (hK k).2 (hint k)
    rw [← map_add_atTop_eq_nat T.cutoff,eventually_map]
    filter_upwards [hW] with n hn
    have heq : B k (n+T.cutoff) = W n := SetLike.coe_injective hn.2.1
    rw [heq]
    exact hn.2.2.2
  have hBm (n : ℕ) : Monotone (fun k => (B k n : Set (F.U n))) := by
    intro k l hkl
    apply interior_mono
    rintro y ⟨a,ha,hya⟩
    exact ⟨a,image_mono (hKm hkl) ha,hya⟩
  have hcover (k n : ℕ) :
      MapsTo (fun x => F.orbit x n) (interior (K k)) (B k n) := by
    intro x hx
    exact interior_mono ((D n).subset_saturation _)
      ((P.orbit_isOpenMap n).image_interior_subset (K k) ⟨x,hx,rfl⟩)
  have hexInt : ∀ Q : Set (F.U 0), IsCompact Q → ∃ k, Q ⊆ interior (K k) := by
    intro Q hQ
    obtain ⟨L,hL,_,hQL⟩ := exists_compact_connected_cover_neighborhood (P.cover 0) Q hQ
    obtain ⟨k,hLk⟩ := hex L hL
    exact ⟨k,hQL.trans (interior_mono hLk)⟩
  have hloop := T.eventually_marked_leaf_containsEssentialLoop D hcanonical.2.2.2.2.2
  have hopen (k : ℕ) : ∀ᶠ n in atTop,
      ContainsEssentialLoop (B k n : Set (F.U n)) ∧
      IsDoublyConnected (B k n) ∧
      MapsTo (F.map n) (B k n) (B k (n+1)) ∧
      IsCoveringMap (Set.rangeFactorization (fun x : B k n => F.map n x)) ∧
      ∀ x ∈ B k n,
        deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0 := by
    let l := sInf ((u 0) '' K k)
    let r := sSup ((u 0) '' K k)
    have himage : (u 0) '' K k = Icc l r :=
      eq_Icc_of_connected_compact ((hK k).2.image (u 0) (u 0).continuous.continuousOn)
        ((hK k).1.image (u 0).continuous)
    have hzint : z ∈ interior (K k) :=
      interior_mono (hseed.trans (hKm (Nat.zero_le k))) (hLz (mem_singleton z))
    have hzi : u 0 z ∈ Ioo l r := by
      have h := (ho 0).image_interior_subset (K k) ⟨z,hzint,rfl⟩
      simpa only [himage,interior_Icc] using h
    have hlr : l < r := hzi.1.trans hzi.2
    have hclosedCov := compact_orbit_saturations_coverings F u D hh ho hrec hbands
      (K k) (hK k).1 l r hlr himage
    filter_upwards [(hdata k).1,hmodels k,hbands (K k) (hK k).1,hloop,hclosedCov,
      (tendsto_add_atTop_nat 1).eventually (hbands (K k) (hK k).1)]
      with n hn hmodel hband hl hcov hbandNext
    obtain ⟨hcompact,_,_,_,hmap,hreg⟩ := hn
    obtain ⟨ρ,hρ,hρ1,hρmodel⟩ := hmodel
    obtain ⟨_,W,hW,hAW,hleaves,hfibres,_⟩ := hband
    have him : (u n) '' ((fun x => F.orbit x n) '' K k) = Icc l r := by
      rw [image_image]
      simpa only [hvalue] using himage
    have hleaf' : ∀ x ∈ ((fun x => F.orbit x n) '' K k),
        (D n).leaf x = levelComponent (u n) x := by
      rintro _ ⟨x,hx,rfl⟩
      exact (hleaves x hx).1
    have hi := (saturation_coordinate_band_interior_and_closure (D n) (u n)
      (u n).continuous (ho n) _ W hW hAW hcompact.isClosed hleaf' hfibres hlr him).2.1
    have hleafB : (D n).leaf (F.orbit z n) ⊆ (B k n : Set (F.U n)) := by
      intro y hy
      change y ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K k))
      rw [hi]
      refine ⟨hAW ⟨F.orbit z n,mem_image_of_mem _ (interior_subset hzint),hy⟩,?_⟩
      change u n y ∈ Ioo l r
      rw [hconst n (F.orbit z n) y hy,hvalue]
      exact hzi
    have hess : ContainsEssentialLoop ((D n).leaf (F.orbit z n)) := by
      simpa only [P.cover_zero] using hl
    refine ⟨hess.mono hleafB,hρmodel.isDoublyConnected hρ.le hρ1,?_,?_,?_⟩
    · intro x hx
      have hImage : F.map n '' ((D n).saturation ((fun x => F.orbit x n) '' K k)) ⊆
          (D (n+1)).saturation ((fun x => F.orbit x (n+1)) '' K k) := by
        rintro _ ⟨a,ha,rfl⟩
        exact hmap ha
      exact interior_mono hImage
        ((P.system_map_isOpenMap n).image_interior_subset _ ⟨x,hx,rfl⟩)
    · obtain ⟨hcNext,WNext,hWNext,hAWNext,hleavesNext,hfibresNext,_⟩ := hbandNext
      have himNext : (u (n+1)) '' ((fun x => F.orbit x (n+1)) '' K k) = Icc l r := by
        rw [image_image]
        simpa only [hvalue] using himage
      have hiNext := (saturation_coordinate_band_interior_and_closure (D (n+1)) (u (n+1))
        (u (n+1)).continuous (ho (n+1)) _ WNext hWNext hAWNext hcNext.isClosed (by
          rintro _ ⟨x,hx,rfl⟩
          exact (hleavesNext x hx).1) hfibresNext hlr himNext).2.1
      obtain ⟨hmClosed,hcovClosed,hsurjClosed⟩ := hcov
      have hpre : ∀ x ∈ (D n).saturation ((fun x => F.orbit x n) '' K k),
          F.map n x ∈ (B k (n+1) : Set (F.U (n+1))) ↔ x ∈ (B k n : Set (F.U n)) := by
        intro x hx
        change F.map n x ∈ interior ((D (n+1)).saturation ((fun x => F.orbit x (n+1)) '' K k)) ↔
          x ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K k))
        rw [hi,hiNext]
        simp only [mem_inter_iff,mem_preimage,hAW hx,hAWNext (hmClosed hx),true_and,←hrec n x]
      obtain ⟨hmOpen,hcovOpen,hsurjOpen⟩ := covering_restrict_of_preimage
        (F.map n) hmClosed hcovClosed hsurjClosed interior_subset interior_subset hpre
      exact covering_rangeFactorization_subtype
        (fun x : B k n => (⟨F.map n x,hmOpen x.property⟩ : B k (n+1))) hcovOpen hsurjOpen
    · intro x hx
      exact hreg x (interior_subset hx)
  exact diagonal_absorbing_open_annuli F K hexInt B hBm hopen (fun k => (hdata k).2) hcover

end MCWDClassification.PreferredDiscLift
