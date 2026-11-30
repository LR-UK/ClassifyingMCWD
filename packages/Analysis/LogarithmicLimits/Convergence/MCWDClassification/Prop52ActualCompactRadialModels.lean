module
public import MCWDClassification.Prop52CompactRadialDepthControl

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Retain the ACTUAL harmonic radial models and uniform two-sided height
margins for all images of any chosen compact full-coordinate set. This is
the actual geometric data needed by the fixed-centre bounded-loss application,
with no annulus or depth condition supplied as a source hypothesis. -/
theorem exists_actual_compact_enclosing_radial_models
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K) :
    ∃ (l r δ : ℝ) (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      0 < δ ∧ (l < (c discZero).im ∧ (c discZero).im < r) ∧
      (∀ᶠ n in atTop, IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) ∧
        F.orbit z (n + A.cutoff) ∈ B n ∧
        range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ⊆ B n ∧
        (∀ ζ ∈ K, C.fullPoint n ζ ∈ B n ∧ l + δ ≤ u (n + A.cutoff) (C.fullPoint n ζ) ∧
          u (n + A.cutoff) (C.fullPoint n ζ) ≤ r - δ) ∧
        ∃ (t : ℝ) (e : OpenPartialHomeomorph (B n) ℂ), 0 < t ∧ e.source = univ ∧
          e.target = {w : ℂ | Real.exp (-(2 * Real.pi / t) * (r - l)) < ‖w‖ ∧ ‖w‖ < 1} ∧
          (∀ x : B n, ‖e x‖ = Real.exp (-(2 * Real.pi / t) * (u (n + A.cutoff) x - l))) ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
          conformalAnnulusModulus (B n) = ENNReal.ofReal ((r - l) / t)) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨S, a, b, l, r, hS, hSc, hSΩ, hab, hlr, hrect, h0S, hKinside⟩ :=
    A.prop52_retained_rectangle_for_compact_coordinates hc K hK hKt h0K
  obtain ⟨B, hB, hmod⟩ := C.exists_enclosing_annuli_for_actual_fundamental_curves hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S
  have hmargins : ∀ ζ ∈ K, l < (c discZero).im * (ζ.im + 1) ∧
      (c discZero).im * (ζ.im + 1) < r := by
    intro ζ hζ
    have h := hKinside ζ hζ
    rw [hrect] at h
    have him : (c discZero + ((c discZero).im : ℂ) * ζ).im = (c discZero).im * (ζ.im + 1) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    have hheight : l < (c discZero + ((c discZero).im : ℂ) * ζ).im ∧
        (c discZero + ((c discZero).im : ℂ) * ζ).im < r := h.2.2
    simpa only [him] using hheight
  have h0 : l < (c discZero).im ∧ (c discZero).im < r := by
    simpa only [Complex.zero_im, zero_add, mul_one] using hmargins 0 h0K
  have hcomponent : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff)) := hB.mono fun _ hn => hn.2.2.2.2
  have hradial := A.prop52_actual_enclosing_components_full_radial_coordinates hc u hu
    S hS hSc hSΩ a b l r hab hrect hlr h0S B hcomponent
  obtain ⟨δ, hδ, hdeep⟩ := C.exists_uniform_compact_actual_height_margins hc u hu K hK hKt h0K l r hmargins
  have hKpre := C.eventual_compact_coordinate_subset_height_preimage hc u hu K hK hKc hKt h0K l r hmargins
  refine ⟨l, r, δ, B, hδ, h0, ?_, hmod⟩
  filter_upwards [hB, hradial, hdeep, hKpre] with n hn hrn hdn hkn
  refine ⟨hn.1, hn.2.2.2.2, hn.2.2.1, hn.2.2.2.1, ?_, hrn⟩
  intro ζ hζ
  have hζS := connectedComponentIn_subset
    ((C.planeChart n).target ∩ (C.fullPoint n) ⁻¹' connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) 0 (hkn hζ)
  have hζB : C.fullPoint n ζ ∈ B n := by
    change C.fullPoint n ζ ∈ (B n : Set (F.U (n + A.cutoff)))
    rw [hn.2.2.2.2]
    exact hζS.2
  exact ⟨hζB, hdn ζ hζ⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
