module
public import MCWDClassification.ThinSystemModelAnnulusModulus
public import MCWDClassification.BandAnnulusRadialCoordinate

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Retain the actual enclosing radial coordinate and compact seed control,
rather than discarding them when recording only the annulus modulus. -/
theorem exists_enclosing_radial_annulus_components
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ A.domain)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r})
    (hlr : l < r) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ V : ℕ → Set unitDisc,
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < R}) ∧
      ∀ᶠ n in atTop, (V n).Nonempty ∧
        (fun x => c (G (n + A.cutoff) x)) '' V n = interior S ∧
        ∀ q ∈ V n, ∃ B : TopologicalSpace.Opens (F.U (n + A.cutoff)),
          (B : Set (F.U (n + A.cutoff))) = connectedComponentIn
            ((u (n + A.cutoff)) ⁻¹' Ioo l r) ((P.cover (n + A.cutoff)).projection q) ∧
          ∃ (t : ℝ) (e : OpenPartialHomeomorph B ℂ), 0 < t ∧ e.source = univ ∧
            e.target = {w : ℂ | Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
            ∀ x : B, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u (n + A.cutoff) x - l)) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv x
    obtain ⟨s, hsx, hs⟩ := A.limit_identity v hv x
    exact ⟨s, hsx, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]; exact convex_halfSpace_im_gt 0
    · rw [heq]; exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x : unitDisc => A.forward (x : ℂ)) := by
    have heq : (fun x : unitDisc => A.forward (x : ℂ)) = c := funext A.coordinate_eq
    rw [heq]
    exact hc
  have hdescent (n : ℕ) (x : unitDisc) :
      u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection x) =
        (A.forward (G (n + A.cutoff) x : ℂ)).im := by
    rw [A.coordinate_eq]
    exact hu _ _
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ := exists_annular_returning_band_homeomorph_with_bounded_seeds
    (fun n => P.cover (n + A.cutoff)) (fun n => G (n + A.cutoff))
    (fun n => A.holomorphic (n + A.cutoff)) hlim H A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous A.forward_maps A.inverse_maps
    A.left_inverse A.right_inverse A.translations
    (fun n => A.hom (n + A.cutoff)) (fun n => A.equivariant (n + A.cutoff))
    A.deck A.deck_limit (Eventually.of_forall A.deck_nonidentity)
    (fun n => (u (n + A.cutoff) : F.U (n + A.cutoff) → ℝ)) hdescent
    S hS hSc hSΩ a b l r hab hrect hlr hhol
  refine ⟨R, hR0, hR1, V, hVR, ?_⟩
  filter_upwards [hV] with n hn
  have hmid : (⟨(a + b) / 2, (l + r) / 2⟩ : ℂ) ∈ interior S := by
    rw [hrect]
    change a < (a + b) / 2 ∧ (a + b) / 2 < b ∧ l < (l + r) / 2 ∧ (l + r) / 2 < r
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hnon : (V n).Nonempty := by
    rw [← hn.2.1] at hmid
    obtain ⟨x, hx, _⟩ := hmid
    exact ⟨x, hx⟩
  refine ⟨hnon, ?_, ?_⟩
  · simpa only [A.coordinate_eq] using hn.2.1
  · intro q hq
    obtain ⟨U, hU, hret, E, hE⟩ := hn.2.2
    obtain ⟨B, hB, himage, t, e, ht, hs, htarget, hnorm, hinner⟩ :=
      coordinate_band_descends_with_closed_inner_models (P.cover (n + A.cutoff))
        (u (n + A.cutoff)) (u (n + A.cutoff)).continuous
        (fun x => A.forward (G (n + A.cutoff) x : ℂ))
        (hhol.comp (A.holomorphic (n + A.cutoff))) (hdescent n)
        U l r hlr E hE q (hret q hq).1 (A.deck n) (A.deck_nonidentity n) (hret q hq).2 (by
          intro δ
          obtain ⟨v, hv⟩ := A.translations (A.hom (n + A.cutoff) δ).val
            (A.hom (n + A.cutoff) δ).property
          refine ⟨v, ?_⟩
          intro x
          rw [A.equivariant]
          exact hv (G (n + A.cutoff) x))
    refine ⟨B, ?_, t, e, ht, hs, htarget, hnorm⟩
    simpa only [Set.preimage, Set.mem_Ioo] using hB

/-- For a compact seed's exact height interval, the enclosing radial
component has a base point in its saturation at a strictly interior height. -/
theorem eventually_radial_components_meeting_saturation
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (L : Set (F.U 0)) (hL : IsCompact L)
    (hleaves : ∀ᶠ n in atTop, ∀ x ∈ L,
      (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n))
    {l r : ℝ} (hlr : l < r) (himage : (u 0) '' L = Icc l r) :
    ∀ᶠ n in atTop, ∃ (q : unitDisc) (B : TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (P.cover (n + A.cutoff)).projection q ∈
        (D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' L) ∧
      u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection q) ∈ Ioo l r ∧
      (B : Set (F.U (n + A.cutoff))) = connectedComponentIn
        ((u (n + A.cutoff)) ⁻¹' Ioo l r) ((P.cover (n + A.cutoff)).projection q) ∧
      ∃ (t : ℝ) (e : OpenPartialHomeomorph B ℂ), 0 < t ∧ e.source = univ ∧
        e.target = {w : ℂ | Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
        ∀ x : B, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u (n + A.cutoff) x - l)) := by
  have endpoint (v : ℝ) (hv : v ∈ Icc l r) : ∃ x, (c x).im = v := by
    rw [← himage] at hv
    obtain ⟨y, hy, hyv⟩ := hv
    obtain ⟨x, rfl⟩ := (P.cover 0).surjective y
    exact ⟨G 0 x, (hu 0 x).symm.trans hyv⟩
  obtain ⟨S, hS, hSc, hSΩ, hrect⟩ := A.exists_rectangle_for_height_endpoints hlr
    (endpoint l ⟨le_rfl, hlr.le⟩) (endpoint r ⟨hlr.le, le_rfl⟩)
  obtain ⟨R, hR0, hR1, V, hVR, hV⟩ := A.exists_enclosing_radial_annulus_components
    hc u hu S hS hSc hSΩ (-1) 1 l r (by norm_num) hrect hlr
  have hmem := A.eventually_bounded_lifts_mem_orbit_saturation u hu hrec D L hL hleaves hR1
  filter_upwards [hV, (tendsto_add_atTop_nat A.cutoff).eventually hmem] with n hn hm
  obtain ⟨q, hq⟩ := hn.1
  have hqi : c (G (n + A.cutoff) q) ∈ interior S := hn.2.1 ▸ mem_image_of_mem _ hq
  rw [hrect] at hqi
  have hheight : u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection q) ∈ Ioo l r := by
    rw [hu]
    exact hqi.2.2
  have hsat := hm q (hVR n hq).le (by rw [himage]; exact ⟨hheight.1.le, hheight.2.le⟩)
  obtain ⟨B, hB, t, e, ht, hs, htarget, hnorm⟩ := hn.2.2 q hq
  exact ⟨q, B, hsat, hheight, hB, t, e, ht, hs, htarget, hnorm⟩

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
