module
public import MCWDClassification.AnnulusCoordinateFibres
public import MCWDClassification.ClosedHeightBandAnnulus

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Recover the actual radius from the checked strip modulus formula. -/
theorem annulus_radius_eq_exp_of_modulus
    (ρ height t : ℝ) (hρ : 0 < ρ)
    (hm : roundAnnulusModulus ρ 1 = height / t) :
    ρ = Real.exp (-(2 * Real.pi / t) * height) := by
  have hm' : -Real.log ρ / (2 * Real.pi) = height / t := by
    simpa only [roundAnnulusModulus, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (ne_of_gt hρ), Real.log_one, zero_sub] using hm
  have hmul := (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    Real.pi_ne_zero)).mp hm'
  have hlog : Real.log ρ = -(2 * Real.pi / t) * height := by
    linear_combination -hmul
  rw [← hlog, Real.exp_log hρ]

/-- The actual lifted-band descent supplies an enclosing annulus coordinate
with its exact radial law, and every strict closed inner height band has a
closed round-annulus model. -/
theorem coordinate_band_descends_with_closed_inner_models
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → ℝ) (hucont : Continuous u)
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ) (hlr : l < r)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A)
    (γ : discDeckGroup p) (hne : γ ≠ 1) (hret : γ.val.val a ∈ A)
    (htrans : ∀ δ : discDeckGroup p, ∃ t : ℝ, ∀ x : unitDisc,
      q (δ.val.val x) = q x + (t : ℂ)) :
    ∃ B : TopologicalSpace.Opens M,
      (B : Set M) = connectedComponentIn {y | l < u y ∧ u y < r} (p.projection a) ∧
      p.projection '' (A : Set unitDisc) = B ∧
      ∃ (t : ℝ) (e : OpenPartialHomeomorph B ℂ), 0 < t ∧ e.source = univ ∧
        e.target = {w : ℂ | Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
        (∀ x : B, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u x - l))) ∧
        ∀ c d : ℝ, l < c → c < d → d < r →
          ∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
            (↥((fun x : B => u x) ⁻¹' Icc c d) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β}) := by
  obtain ⟨B, hB, hc, himage, t, ρ, e, ht, hρ, hρ1, hs, htarget, hexp, hehol, heihol, hmod⟩ :=
    coordinate_band_descends_to_annulus p u hucont q hq hu A l r hlr E hE a ha γ hne hret htrans
  obtain ⟨B', hB', hc', hbase, hA, himage'⟩ :=
    exists_downstairs_band_lifted_region p u hucont q hq.continuous hu A l r E hE a ha
  have hBB : B' = B := SetLike.coe_injective (hB'.trans hB.symm)
  subst B'
  have honto : p.projection '' (liftedOpenRegion p B a : Set unitDisc) = B := by
    rw [← hA]
    exact himage
  have hnorm := annulus_coordinate_norm_from_cover p B a q u l t hu honto e hexp
  have hρexp := annulus_radius_eq_exp_of_modulus ρ (r - l) t hρ hmod
  have htarget' : e.target = {w : ℂ |
      Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} := by
    simpa only [hρexp] using htarget
  refine ⟨B, hB, himage, t, e, ht, hs, htarget', hnorm, ?_⟩
  intro c d hlc hcd hdr
  exact closed_height_band_model_in_enclosing_annulus e hs (fun x : B => u x)
    (2 * Real.pi / t) l r c d (div_pos (mul_pos (by norm_num) Real.pi_pos) ht)
    hlc hcd hdr hnorm htarget'

end MCWDClassification
