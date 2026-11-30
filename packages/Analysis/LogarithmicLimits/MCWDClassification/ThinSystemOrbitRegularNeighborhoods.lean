module
public import MCWDClassification.ThinSystemRegularNeighborhoods
public import MCWDClassification.CompactOrbitDiscBounds

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Common leaf neighbourhoods uniformly over the forward images of an
arbitrary compact subset of U_0, using the fixed-disc orbit bound in the
paper's annulus proof. The coordinates are chosen before the compact set. -/
theorem exists_descended_coordinates_with_orbit_regular_neighborhoods_with_model
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
      (u : ∀ n, C(F.U n, ℝ)),
      (∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧ Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c ∘ G n)) ∧
      (∀ n, ¬ ∃ v : ℂ, ∀ a, c (G n a) = v) ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      Nonempty (AnnularCoordinateData P G H c) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        ∃ W : Set (F.U n), IsOpen W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n)) ∧
            levelComponent (u n) (F.orbit x n) ⊆ W) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
      ∀ x ∈ W,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hmodel, hcompact⟩ :=
    P.exists_descended_coordinates_with_regular_neighborhoods_with_model hF hthin
  refine ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hmodel, ?_⟩
  intro K hK
  obtain ⟨B, _, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B}
  have hL : IsCompact L := disc_sublevel_isCompact discZero B
  filter_upwards [hcompact L hL] with n hn
  obtain ⟨W, hW, hleaves, hlevels, hcharts⟩ := hn
  refine ⟨W, hW, ?_, hlevels, hcharts⟩
  intro x hx
  obtain ⟨a, ha, hax⟩ := hcover n ⟨x, hx, rfl⟩
  have haL : a ∈ L := by
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B
    change RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B at ha
    exact ha.le
  change (P.cover n).projection a = F.orbit x n at hax
  rw [← hax]
  exact hleaves a haL


theorem exists_descended_coordinates_with_orbit_regular_neighborhoods
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
      (u : ∀ n, C(F.U n, ℝ)),
      (∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧ Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c ∘ G n)) ∧
      (∀ n, ¬ ∃ v : ℂ, ∀ a, c (G n a) = v) ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        ∃ W : Set (F.U n), IsOpen W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n)) ∧
            levelComponent (u n) (F.orbit x n) ⊆ W) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
      ∀ x ∈ W,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, _, hn⟩ :=
    P.exists_descended_coordinates_with_orbit_regular_neighborhoods_with_model hF hthin
  exact ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hn⟩

end MCWDClassification.PreferredDiscLift
