module
public import MCWDClassification.ThinSystemEnclosingAnnulusCoordinates
public import MCWDClassification.ClosedSubbandIdentification
public import MCWDClassification.NestedOrbitSaturationInteriors

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The exact late orbit-leaf saturation is a closed topological annulus.
The enclosing coordinate is restricted to the full inner height band. -/
theorem closed_round_models_of_regular_orbit_bands_of_transverse_interval
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (ho : ∀ n, IsOpenMap (u n))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hconst : ∀ n x y, y ∈ (D n).leaf x → u n y = u n x)
    (hbands : ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (sInf ((u 0) '' K) < sSup ((u 0) '' K)) →
      ∀ᶠ n in atTop, ∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
        (((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) ≃ₜ
          {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β}) := by
  intro K hK hconn hwidth
  obtain ⟨L, hL, hconnL, hKL⟩ := exists_compact_connected_cover_neighborhood (P.cover 0) K hK
  obtain ⟨l, a, b, r, hla, hab, hbr, hLi, hbounds⟩ :=
    exists_nested_coordinate_margins (u 0) (u 0).continuous (ho 0)
      K L hK hconn.nonempty hL hconnL hKL
  have hlr : l < r := hla.trans_le (hab.trans hbr.le)
  let c₀ := sInf ((u 0) '' K)
  let d₀ := sSup ((u 0) '' K)
  have hKi : (u 0) '' K = Icc c₀ d₀ :=
    eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  have hcd : c₀ < d₀ := hwidth
  have hcK : c₀ ∈ (u 0) '' K := hKi.symm ▸ (show c₀ ∈ Icc c₀ d₀ from ⟨le_rfl, hcd.le⟩)
  have hdK : d₀ ∈ (u 0) '' K := hKi.symm ▸ (show d₀ ∈ Icc c₀ d₀ from ⟨hcd.le, le_rfl⟩)
  obtain ⟨xc, hxc, hxcval⟩ := hcK
  obtain ⟨xd, hxd, hxdval⟩ := hdK
  have hlc : l < c₀ := hla.trans_le (hxcval ▸ (hbounds xc hxc).1)
  have hdr : d₀ < r := (hxdval ▸ (hbounds xd hxd).2).trans_lt hbr
  have hleaves : ∀ᶠ n in atTop, ∀ x ∈ L,
      (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) :=
    (hbands L hL).mono (fun n hn x hx => (hn.2.choose_spec.2.2.1 x hx).1)
  have hradial := A.eventually_radial_components_meeting_saturation hc u hu hrec D L hL hleaves hlr hLi
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  filter_upwards [hradial, (tendsto_add_atTop_nat A.cutoff).eventually (hbands K hK),
    (tendsto_add_atTop_nat A.cutoff).eventually (hbands L hL)] with n hrad hk hl
  let m := n + A.cutoff
  let K' := (fun x => F.orbit x m) '' K
  let L' := (fun x => F.orbit x m) '' L
  let S₀ := (D m).saturation K'
  let S₁ := (D m).saturation L'
  obtain ⟨hc₀, W₀, hW₀, hAW₀, hleaf₀, hf₀, hr₀⟩ := hk
  obtain ⟨hc₁, W₁, hW₁, hAW₁, hleaf₁, hf₁, hr₁⟩ := hl
  have him₀ : (u m) '' K' = Icc c₀ d₀ := by
    change (u m) '' ((fun x => F.orbit x m) '' K) = _
    rw [image_image]; simpa only [hvalue] using hKi
  have him₁ : (u m) '' L' = Icc l r := by
    change (u m) '' ((fun x => F.orbit x m) '' L) = _
    rw [image_image]; simpa only [hvalue] using hLi
  have hshape₀ := (saturation_coordinate_band_interior_and_closure (D m) (u m)
    (u m).continuous (ho m) K' W₀ hW₀ hAW₀ hc₀.isClosed (by
      rintro y ⟨x, hx, rfl⟩; exact (hleaf₀ x hx).1) hf₀ hcd him₀).1
  obtain ⟨hshape₁, hi₁, hcl₁⟩ := saturation_coordinate_band_interior_and_closure (D m) (u m)
    (u m).continuous (ho m) L' W₁ hW₁ hAW₁ hc₁.isClosed (by
      rintro y ⟨x, hx, rfl⟩; exact (hleaf₁ x hx).1) hf₁ hlr him₁
  have hSi : (u m) '' S₁ = Icc l r := by
    rw [(D m).image_saturation_eq (u m) L' (fun x hx y hy => hconst m x y hy)]
    exact him₁
  have hconnected := isConnected_interior_coordinate_band (u m) (u m).continuous (ho m)
    S₁ W₁ hc₁.isClosed hW₁ hlr hshape₁ hSi hf₁
  obtain ⟨q, B, hpoint, hheight, hB, t, e, ht, hs, htarget, hnorm⟩ := hrad
  have hpointint : (P.cover m).projection q ∈ interior S₁ := by
    rw [hi₁]
    exact ⟨hAW₁ hpoint, hheight⟩
  have hBint : (B : Set (F.U m)) = interior S₁ := hB.trans
    (interior_closed_band_eq_component (u m) (u m).continuous (ho m) S₁ W₁
      hc₁.isClosed hW₁ hlr hshape₁ hconnected.isPreconnected _ hpointint).symm
  have hAB : S₀ ⊆ B := by
    rw [hBint]
    apply saturation_subset_interior_of_band (D m) (u m) (u m).continuous (ho m)
      K' L' W₁ (image_mono (hKL.trans interior_subset)) hc₁.isClosed hW₁ l r hlr hshape₁
    · intro x hx y hy; exact hconst m x y hy
    · rintro x ⟨y, hy, rfl⟩
      rw [hvalue]
      exact ⟨hla.trans_le (hbounds y hy).1, (hbounds y hy).2.trans_lt hbr⟩
  have hne : S₀.Nonempty := by
    obtain ⟨y, hy⟩ := hconn.nonempty
    exact ⟨F.orbit y m, (D m).subset_saturation K' (mem_image_of_mem _ hy)⟩
  exact closed_band_round_model_of_enclosing_coordinate B e hs (u m)
    (2 * Real.pi / t) l r c₀ d₀ (div_pos (mul_pos (by norm_num) Real.pi_pos) ht)
    hlc hcd hdr hnorm htarget S₀ W₀ hc₀.isClosed hW₀ hAB hshape₀ hne

/-- Compatibility with the earlier non-empty-interior formulation. -/
theorem closed_round_models_of_regular_orbit_bands
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (ho : ∀ n, IsOpenMap (u n))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hconst : ∀ n x y, y ∈ (D n).leaf x → u n y = u n x)
    (hbands : ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
      ∀ᶠ n in atTop, ∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
        (((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) ≃ₜ
          {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β}) := by
  intro K hK hconn hint
  let l := sInf ((u 0) '' K)
  let r := sSup ((u 0) '' K)
  have himage : (u 0) '' K = Icc l r :=
    eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  obtain ⟨x, hx⟩ := hint
  have hxi : u 0 x ∈ interior ((u 0) '' K) :=
    (ho 0).image_interior_subset K (mem_image_of_mem (u 0) hx)
  rw [himage, interior_Icc] at hxi
  exact A.closed_round_models_of_regular_orbit_bands_of_transverse_interval hc u D hu ho hrec hconst hbands
    K hK hconn (hxi.1.trans hxi.2)

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
