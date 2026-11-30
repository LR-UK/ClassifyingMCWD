module
public import MCWDClassification.Prop52FullRadialAnnulusComponents

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)}

/-- Recover the exact holomorphic radial coordinate on the SAME enclosing
height components selected previously. Its modulus and SAME u-height law are
retained together, rather than discarded by the topological annulus wrapper. -/
theorem prop52_actual_enclosing_components_full_radial_coordinates
    (A : AnnularCoordinateData P G H c) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ A.domain)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r})
    (hlr : l < r) (h0S : c discZero ∈ interior S)
    (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)))
    (hB : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) :
    ∀ᶠ n in atTop, ∃ (t : ℝ) (e : OpenPartialHomeomorph (B n) ℂ),
      0 < t ∧ e.source = univ ∧
      e.target = {w : ℂ | Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
      (∀ x : B n, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u (n + A.cutoff) x - l))) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      conformalAnnulusModulus (B n) = ENNReal.ofReal ((r - l) / t) := by
  obtain ⟨R, hR, hR1, V, hVR, hV⟩ := A.prop52_exists_full_radial_annulus_components hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr
  have himage : ∀ᶠ n in atTop, (fun x => c (G (n + A.cutoff) x)) '' V n = interior S :=
    hV.mono fun _ hn => hn.2.1
  obtain ⟨ε, hε, hseed⟩ := A.prop52_small_disc_in_bounded_full_coordinate_seeds V R hR hR1
    (fun n x hx => hVR n hx) (interior S) isOpen_interior h0S himage
  filter_upwards [hV, hseed, hB] with n hn hs hBn
  have hzeroV : discZero ∈ V n := hs discZero (by simpa only [discZero, norm_zero] using hε)
  obtain ⟨B', hB', t, e, ht, heS, heT, heNorm, heHol, heiHol, heMod⟩ := hn.2.2 discZero hzeroV
  rw [P.cover_zero] at hB'
  have hBB : B' = B n := SetLike.coe_injective (hB'.trans hBn.symm)
  subst B'
  exact ⟨t, e, ht, heS, heT, heNorm, heHol, heiHol, heMod⟩

/-- The marked point's actual height converges to the SAME retained c(0)
height. Consequently fixed enclosing height endpoints give two positive
limiting margins at the normalized plane point1. -/
theorem prop52_base_orbit_height_tendsto
    (A : AnnularCoordinateData P G H c) (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) :
    Tendsto (fun n => u (n + A.cutoff) (F.orbit z (n + A.cutoff))) atTop (𝓝 (c discZero).im) := by
  have hlim : TendstoLocallyUniformly G id atTop := A.limit_identity
  have hpoint : Tendsto (fun n => G n discZero) atTop (𝓝 discZero) :=
    hlim.tendsto_comp continuousAt_id tendsto_const_nhds
  have hG := hpoint.comp (tendsto_add_atTop_nat A.cutoff)
  have hheight := ((Complex.continuous_im.comp c.continuous).tendsto discZero).comp hG
  apply hheight.congr'
  exact Eventually.of_forall fun n => by
    change (c (G (n + A.cutoff) discZero)).im = u (n + A.cutoff) (F.orbit z (n + A.cutoff))
    rw [← P.cover_zero (n + A.cutoff), hu]
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData



