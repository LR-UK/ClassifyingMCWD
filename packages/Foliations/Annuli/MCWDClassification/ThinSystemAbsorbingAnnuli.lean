module
public import MCWDClassification.AbsorbingAnnulusDiagonal
public import MCWDClassification.CompactConnectedCoverNeighborhood
public import MCWDClassification.AnnularEssentialLoops
public import MCWDClassification.FoliationOrbitTransport

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The annular part of the proof of Theorem 1.9: one canonical foliation
supplies compact closed annuli with diverging intrinsic interior moduli,
forward inclusions, no critical points and absorption of every compact set.
Each late annulus also contains a loop essential in the ambient surface.
The same foliation is uniquely contracting at every time and all iterates
preserve its leaves. The exact image-foliation formulation of dynamicality
and the final meromorphic statement are separate obligations. -/
theorem exists_compact_absorbing_closed_annuli
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
      (A : ∀ n, Set (F.U n)) (V : ∀ n, TopologicalSpace.Opens (F.U n)),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop,
        ContainsEssentialLoop (A n) ∧ IsCompact (A n) ∧
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
          ((A n) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
        interior (A n) = V n ∧ A n = closure (V n : Set (F.U n)) ∧
        MapsTo (F.map n) (A n) (A (n + 1)) ∧
        ∀ x ∈ A n,
          deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (V n)) atTop (𝓝 ⊤) ∧
      (∀ Q : Set (F.U 0), IsCompact Q →
        ∀ᶠ n in atTop, MapsTo (fun x => F.orbit x n) Q (A n)) ∧
      (∀ n x, x ∈ A n → (D n).leaf x ⊆ A n) ∧
      (∀ k, (F.shift k).IsContractingFoliation (D k) ∧
        ∀ E : SingularAnalyticFoliation (F.U k),
          (F.shift k).IsContractingFoliation E → ∀ a, E.leaf a = (D k).leaf a) ∧
      (∀ k a, MapsTo (F.map k) ((D k).leaf a) ((D (k + 1)).leaf (F.map k a))) ∧
      ∀ n a, MapsTo (fun x => F.orbit x n) ((D 0).leaf a) ((D n).leaf (F.orbit a n)) := by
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
  obtain ⟨A, V, hgeom, hmod, habs, hsat⟩ := diagonal_absorbing_closed_annuli
    F D K hKm hex B (fun k => (hdata k).1) (fun k => (hdata k).2)
  have hloop := T.eventually_marked_leaf_containsEssentialLoop D hcanonical.2.2.2.2.2
  have hpoint := habs {z} (isCompact_singleton : IsCompact ({z} : Set (F.U 0)))
  have hcontract (k : ℕ) : (F.shift k).IsContractingFoliation (D k) := by
    intro a x y hx hy
    exact (hd k x y).mp ((hconst k a x hx).trans (hconst k a y hy).symm)
  obtain ⟨C, hstepC, huniqC⟩ := exists_unique_contracting_foliations F hF hthin
  have hsame (k : ℕ) (a : F.U k) : (D k).leaf a = (C k).leaf a :=
    (huniqC k).2 (D k) (hcontract k) a
  have hstep (k : ℕ) (a : F.U k) : MapsTo (F.map k) ((D k).leaf a)
      ((D (k + 1)).leaf (F.map k a)) := by
    rw [hsame k a, hsame (k + 1) (F.map k a)]
    exact hstepC k a
  refine ⟨G, H, c, u, D, A, V, hc, hcanonical, hh, hrec, hd, ?_, hmod, habs, hsat,
    ?_, hstep, mapsTo_orbit_leaf_of_step F D hstep⟩
  · filter_upwards [hgeom, hloop, hpoint] with n hn hl hp
    have hleafloop : ContainsEssentialLoop ((D n).leaf (F.orbit z n)) := by
      simpa only [P.cover_zero] using hl
    exact ⟨hleafloop.mono (hsat n _ (hp (mem_singleton z))), hn⟩
  · intro k
    refine ⟨hcontract k, ?_⟩
    intro E hE a
    exact ((huniqC k).2 E hE a).trans (hsame k a).symm

end MCWDClassification.PreferredDiscLift
