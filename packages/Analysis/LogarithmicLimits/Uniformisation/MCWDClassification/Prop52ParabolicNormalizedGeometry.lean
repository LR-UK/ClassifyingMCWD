module
public import MCWDClassification.Prop52ParabolicCayleyAction
public import MCWDClassification.Prop52ActualParabolicCandidateConvergence

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The positive-scale coalescing logarithmic candidate is exactly the
already verified full boundaryStrip normalization, at centre-1/epsilon. -/
theorem prop52_positive_scale_log_eq_normalized_strip
    (a : Circle) (ε : ℝ) (hε : 0 < ε) (z : unitDisc) :
    (Complex.log (1 + (ε : ℂ) * boundaryCayley a z) -
      Complex.log (1 + (ε : ℂ) * Complex.I)) /
      ((Complex.log (1 + (ε : ℂ) * Complex.I)).im : ℂ) =
    (boundaryStrip a (-ε⁻¹) z - boundaryStrip a (-ε⁻¹) 0) /
      ((boundaryStrip a (-ε⁻¹) 0).im : ℂ) := by
  have hI : boundaryCayley a 0 = Complex.I := by
    simp [boundaryCayley, RiemannDynamics.cayleyToHalfPlane]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hlog (w : unitDisc) : boundaryStrip a (-ε⁻¹) w =
      Complex.log (1 + (ε : ℂ) * boundaryCayley a w) + (Real.log ε⁻¹ : ℂ) := by
    have hw : 1 + (ε : ℂ) * boundaryCayley a w ∈ translationHalfPlane := by
      change 0 < (1 + (ε : ℂ) * boundaryCayley a w).im
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, zero_mul, zero_add, add_zero]
      exact mul_pos hε (boundaryCayley_mapsTo a w.property)
    have hfactor : boundaryCayley a w - ((-ε⁻¹ : ℝ) : ℂ) =
        ((ε⁻¹ : ℝ) : ℂ) * (1 + (ε : ℂ) * boundaryCayley a w) := by
      push_cast
      field_simp [hεC]
      ring
    unfold boundaryStrip
    rw [hfactor]
    exact log_positive_dilation (inv_pos.mpr hε) hw
  have h0 : boundaryStrip a (-ε⁻¹) 0 =
      Complex.log (1 + (ε : ℂ) * Complex.I) + (Real.log ε⁻¹ : ℂ) := by
    simpa only [show (discZero : ℂ) = 0 from rfl, hI] using hlog discZero
  rw [hlog z, h0]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  congr 1
  ring

/-- The zero-scale candidate is a full normalized half-plane coordinate,
with analytic/injective structure and the exact imageIm>-1. -/
theorem prop52_normalized_halfPlane_geometry (a : Circle) :
    AnalyticOnNhd ℂ (fun z => boundaryCayley a z - Complex.I) (ball 0 1) ∧
      InjOn (fun z => boundaryCayley a z - Complex.I) (ball 0 1) ∧
      boundaryCayley a 0 - Complex.I = 0 ∧
      (fun z => boundaryCayley a z - Complex.I) '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im} := by
  have hI : boundaryCayley a 0 = Complex.I := by simp [boundaryCayley, RiemannDynamics.cayleyToHalfPlane]
  have hraw : boundaryCayley a '' ball (0 : ℂ) 1 = translationHalfPlane := by
    apply Subset.antisymm (boundaryCayley_mapsTo a).image_subset
    intro w hw
    exact ⟨boundaryCayleyInv a w, boundaryCayleyInv_mapsTo a hw, boundaryCayley_boundaryCayleyInv a hw⟩
  refine ⟨?_, ?_, by rw [hI, sub_self], ?_⟩
  · intro z hz
    exact (analyticOnNhd_boundaryCayley a z hz).sub analyticAt_const
  · intro z hz w hw heq
    have h := congrArg (fun v : ℂ => boundaryCayleyInv a (v + Complex.I)) heq
    simpa only [sub_add_cancel, boundaryCayleyInv_boundaryCayley a hz,
      boundaryCayleyInv_boundaryCayley a hw] using h
  · change ((fun w : ℂ => w - Complex.I) ∘ boundaryCayley a) '' ball 0 1 = _
    rw [image_comp, hraw]
    simpa only [Complex.I_im, inv_one, Complex.ofReal_one, mul_one] using
      prop52_affine_normalization_halfPlane_image Complex.I (by simp [translationHalfPlane])

/-- For an actual nontrivial singleton-endpoint deck generator, the SAME
normalized half-plane candidate acts by a nonzero real translation. -/
theorem prop52_normalized_halfPlane_deck_translation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (γ : discDeckGroup p) (hne : γ ≠ 1) (a : Circle)
    (hfixed : discBoundaryFixedPoints γ.val = {(⟨a, by simp⟩ : ClosedDisc)}) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ z : unitDisc,
      boundaryCayley a (γ.val.val z : ℂ) - Complex.I = boundaryCayley a z - Complex.I + (t : ℂ) := by
  obtain ⟨t, ht⟩ := prop52_singleton_boundary_fixed_cayley_translation γ.val a hfixed
  have htne : t ≠ 0 := by
    intro hz
    have heq : boundaryCayley a (γ.val.val discZero : ℂ) = boundaryCayley a discZero := by
      simpa only [hz, Complex.ofReal_zero, add_zero] using ht discZero
    have hi := congrArg (boundaryCayleyInv a) heq
    have hγ0 : γ.val.val discZero = discZero := by
      apply Subtype.ext
      simpa only [boundaryCayleyInv_boundaryCayley a (γ.val.val discZero).property,
        boundaryCayleyInv_boundaryCayley a discZero.property] using hi
    exact discDeckGroup_fixed_point_free p γ hne discZero hγ0
  refine ⟨t, htne, ?_⟩
  intro z
  rw [ht z]
  ring

end MCWDClassification
