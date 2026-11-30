module
public import MCWDClassification.ClosedBandComponent
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.ProperSystemLeaves
public import MCWDClassification.FoliationSaturationCoordinate

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The actual orbit leaf unions in the paper are closures of full open
height components, with the same fixed coordinate interval at every time. -/
theorem exists_orbit_saturations_as_component_closures_with_model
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
      ∀ K : Set (F.U 0), IsCompact K → ∀ l r : ℝ, l < r →
        (u 0) '' K = Icc l r → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        IsConnected (interior ((D n).saturation ((fun x => F.orbit x n) '' K))) ∧
        ∀ a ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K)),
          (D n).saturation ((fun x => F.orbit x n) '' K) =
            closure (connectedComponentIn ((u n) ⁻¹' Ioo l r) a) := by
  obtain ⟨G, H, c, u, D, hmodel, hc, hu, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_model hF hthin
  refine ⟨G, H, c, u, D, hmodel, hc, hu, hh, ho, hrec, ?_⟩
  intro K hK l r hlr hKi
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [F.orbit_succ, ← hrec n]
      exact ih
  filter_upwards [hbands K hK] with n hn
  obtain ⟨hc, W, hW, hAW, hleaves, hfibres, hregular⟩ := hn
  let K' := (fun x => F.orbit x n) '' K
  have him : (u n) '' K' = Icc l r := by
    calc
      (u n) '' K' = (u 0) '' K := by
        ext t
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, ht⟩
          exact ⟨x, hx, (hvalue n x).symm.trans ht⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨F.orbit x n, mem_image_of_mem _ hx, hvalue n x⟩
      _ = Icc l r := hKi
  have hleaf : ∀ x ∈ K', (D n).leaf x = levelComponent (u n) x := by
    rintro x ⟨y, hy, rfl⟩
    exact (hleaves y hy).1
  have hAi : (u n) '' (D n).saturation K' = Icc l r := by
    rw [← him]
    apply Subset.antisymm
    · rintro t ⟨y, ⟨x, hx, hy⟩, rfl⟩
      exact ⟨x, hx, (hconst n x y hy).symm⟩
    · exact image_mono ((D n).subset_saturation K')
  have hband := (saturation_coordinate_band_interior_and_closure (D n) (u n)
    (u n).continuous (ho n) K' W hW hAW hc.isClosed hleaf hfibres hlr him).1
  refine ⟨hc, isConnected_interior_coordinate_band (u n) (u n).continuous
    (ho n) _ W hc.isClosed hW hlr hband hAi hfibres, ?_⟩
  intro a ha
  exact saturation_eq_closure_height_component (D n) (u n) (u n).continuous
    (ho n) K' W hW hAW hc.isClosed hleaf hfibres hlr him hAi a ha

theorem exists_orbit_saturations_as_component_closures
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n, IsOpenMap (u n)) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → ∀ l r : ℝ, l < r →
        (u 0) '' K = Icc l r → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        IsConnected (interior ((D n).saturation ((fun x => F.orbit x n) '' K))) ∧
        ∀ a ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K)),
          (D n).saturation ((fun x => F.orbit x n) '' K) =
            closure (connectedComponentIn ((u n) ⁻¹' Ioo l r) a) := by
  obtain ⟨G, H, c, u, D, _, _, _, hh, ho, hrec, hbands⟩ :=
    P.exists_orbit_saturations_as_component_closures_with_model hF hthin
  exact ⟨u, D, hh, ho, hrec, hbands⟩

/-- The hypotheses on K in Theorem 4.7 supply the nondegenerate fixed
height interval. Thus no interval hypothesis is added to the actual result. -/
theorem exists_compact_connected_orbit_component_closures_with_model
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      Nonempty (AnnularCoordinateData P G H c) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∃ l r : ℝ, l < r ∧ (u 0) '' K = Icc l r ∧ ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        IsConnected (interior ((D n).saturation ((fun x => F.orbit x n) '' K))) ∧
        ∀ a ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K)),
          (D n).saturation ((fun x => F.orbit x n) '' K) =
            closure (connectedComponentIn ((u n) ⁻¹' Ioo l r) a) := by
  obtain ⟨G, H, c, u, D, hmodel, hc, hu, hh, ho, hrec, hbands⟩ :=
    P.exists_orbit_saturations_as_component_closures_with_model hF hthin
  refine ⟨G, H, c, u, D, hmodel, hc, hu, hh, hrec, ?_⟩
  intro K hK hc hi
  let l := sInf ((u 0) '' K)
  let r := sSup ((u 0) '' K)
  have him : (u 0) '' K = Icc l r :=
    eq_Icc_of_connected_compact (hc.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  obtain ⟨x, hx⟩ := hi
  have hxi : u 0 x ∈ interior ((u 0) '' K) :=
    (ho 0).image_interior_subset K (mem_image_of_mem (u 0) hx)
  rw [him, interior_Icc] at hxi
  have hlr : l < r := hxi.1.trans hxi.2
  exact ⟨l, r, hlr, him, hbands K hK l r hlr him⟩

theorem exists_compact_connected_orbit_component_closures
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∃ l r : ℝ, l < r ∧ (u 0) '' K = Icc l r ∧ ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        IsConnected (interior ((D n).saturation ((fun x => F.orbit x n) '' K))) ∧
        ∀ a ∈ interior ((D n).saturation ((fun x => F.orbit x n) '' K)),
          (D n).saturation ((fun x => F.orbit x n) '' K) =
            closure (connectedComponentIn ((u n) ⁻¹' Ioo l r) a) := by
  obtain ⟨G, H, c, u, D, _, _, _, hh, hrec, hbands⟩ :=
    P.exists_compact_connected_orbit_component_closures_with_model hF hthin
  exact ⟨u, D, hh, hrec, hbands⟩

end MCWDClassification.PreferredDiscLift
