module
public import MCWDClassification.ScalarCompositionLaplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
open Set Function Filter Topology InnerProductSpace Laplacian
noncomputable section
namespace MCWDClassification

/-- Local second directional chain rule on the neighbourhood where the
regular-point factorisation is defined, source lines 1135–1136. -/
theorem local_scalar_comp_second_directional (α : ℝ → ℝ) (u : ℂ → ℝ) (z v : ℂ)
    (V : Set ℂ) (I : Set ℝ) (hV : IsOpen V) (hI : IsOpen I)
    (hz : z ∈ V) (hm : MapsTo u V I)
    (hα : DifferentiableOn ℝ α I) (hu : DifferentiableOn ℝ u V)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (huv : DifferentiableAt ℝ (fun w => fderiv ℝ u w v) z) :
    fderiv ℝ (fun w => fderiv ℝ (α ∘ u) w v) z v =
      deriv (deriv α) (u z) * (fderiv ℝ u z v) ^ 2 +
      deriv α (u z) * fderiv ℝ (fun w => fderiv ℝ u w v) z v := by
  have hfirst : (fun w => fderiv ℝ (α ∘ u) w v) =ᶠ[𝓝 z]
      (fun w => deriv α (u w) * fderiv ℝ u w v) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    exact scalar_comp_fderiv_apply α u w v
      ((hα (u w) (hm hw)).differentiableAt (hI.mem_nhds (hm hw)))
      ((hu w hw).differentiableAt (hV.mem_nhds hw))
  rw [hfirst.fderiv_eq]
  have hc := hα'.hasDerivAt.comp_hasFDerivAt z
    ((hu z hz).differentiableAt (hV.mem_nhds hz)).hasFDerivAt
  have hp := hc.mul huv.hasFDerivAt
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hp.fderiv
  calc
    _ = deriv α (u z) * fderiv ℝ (fun w => fderiv ℝ u w v) z v +
        fderiv ℝ u z v * (deriv (deriv α) (u z) * fderiv ℝ u z v) := by
      simpa only [add_apply, smul_apply,
        smul_eq_mul, Function.comp_apply, Pi.mul_def, Function.comp_def] using he
    _ = _ := by ring

/-- The composition Laplacian identity on an open neighbourhood; neither
function is required to be differentiable outside the stated domains. -/
theorem local_laplacian_scalar_comp (α : ℝ → ℝ) (u : ℂ → ℝ) (z : ℂ)
    (V : Set ℂ) (I : Set ℝ) (hV : IsOpen V) (hI : IsOpen I)
    (hz : z ∈ V) (hm : MapsTo u V I)
    (hα : DifferentiableOn ℝ α I) (hu : DifferentiableOn ℝ u V)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z)
    (hdcomp : DifferentiableAt ℝ (fderiv ℝ (α ∘ u)) z) :
    laplacian (α ∘ u) z =
      deriv (deriv α) (u z) * ((fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2) +
      deriv α (u z) * laplacian u z := by
  rw [laplacian_eq_second_partials (α ∘ u) z hdcomp,
    laplacian_eq_second_partials u z hdu,
    local_scalar_comp_second_directional α u z 1 V I hV hI hz hm hα hu hα'
      (hdu.clm_apply (differentiableAt_const 1)),
    local_scalar_comp_second_directional α u z Complex.I V I hV hI hz hm hα hu hα'
      (hdu.clm_apply (differentiableAt_const Complex.I))]
  ring

/-- If both Laplacians vanish and the gradient is nonzero, the scalar
factor has zero second derivative at the attained value, as in line 1136. -/
theorem local_second_deriv_eq_zero_of_harmonic_composition
    (α : ℝ → ℝ) (u : ℂ → ℝ) (z : ℂ)
    (V : Set ℂ) (I : Set ℝ) (hV : IsOpen V) (hI : IsOpen I)
    (hz : z ∈ V) (hm : MapsTo u V I)
    (hα : DifferentiableOn ℝ α I) (hu : DifferentiableOn ℝ u V)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) z)
    (hdcomp : DifferentiableAt ℝ (fderiv ℝ (α ∘ u)) z)
    (hLu : laplacian u z = 0) (hLc : laplacian (α ∘ u) z = 0)
    (hreg : fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    deriv (deriv α) (u z) = 0 := by
  have h := local_laplacian_scalar_comp α u z V I hV hI hz hm hα hu hα' hdu hdcomp
  rw [hLu, hLc, mul_zero, add_zero] at h
  have hpos : 0 < (fderiv ℝ u z 1)^2 + (fderiv ℝ u z Complex.I)^2 := by
    rcases hreg with hr | hi
    · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg (fderiv ℝ u z Complex.I)]
    · nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (fderiv ℝ u z 1)]
  exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt hpos)

/-- The regular-point consequence directly from local harmonicity, using
Mathlib's harmonicity definition to discharge the Laplacian and Hessian data. -/
theorem second_deriv_eq_zero_of_local_harmonic_factor
    (α : ℝ → ℝ) (u : ℂ → ℝ) (z : ℂ) (V : Set ℂ) (I : Set ℝ)
    (hV : IsOpen V) (hI : IsOpen I) (hz : z ∈ V) (hm : MapsTo u V I)
    (hα : DifferentiableOn ℝ α I)
    (hα' : DifferentiableAt ℝ (deriv α) (u z))
    (hu : HarmonicOnNhd u V) (hc : HarmonicAt (α ∘ u) z)
    (hreg : fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    deriv (deriv α) (u z) = 0 := by
  have huz := hu z hz
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (huz.1.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hdcomp : DifferentiableAt ℝ (fderiv ℝ (α ∘ u)) z :=
    (hc.1.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  exact local_second_deriv_eq_zero_of_harmonic_composition α u z V I hV hI hz hm
    hα (hu.contDiffOn.differentiableOn (by norm_num)) hα' hdu hdcomp
    huz.2.eq_of_nhds hc.2.eq_of_nhds hreg

end MCWDClassification
