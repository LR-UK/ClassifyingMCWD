module
public import MCWDClassification.MeromorphicSphericalDensity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Speed in the SAME unit-sphere stereographic metric, for an actual
real differentiable complex curve. No length or conformality is assumed. -/
theorem norm_deriv_stereoEmbed_coe_curve {u : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    ‖deriv (fun s => NoWanderingDomains.stereoEmbed (u s : OnePoint ℂ)) t‖ =
      2 * ‖deriv u t‖ / (1 + ‖u t‖ ^ 2) := by
  let S : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => NoWanderingDomains.stereoEmbed (w : OnePoint ℂ)
  have hS : DifferentiableAt ℝ S (u t) :=
    NoWanderingDomains.differentiableAt_stereoEmbed_comp_coe (differentiableAt_id (𝕜 := ℂ))
  have hg := hS.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hg).norm
  have h2 := (hasDerivAt_iff_tendsto_slope.mp hu.hasDerivAt).norm
  have hsq : Tendsto (fun s => Real.sqrt (1 + ‖u s‖ ^ 2)) (𝓝 t)
      (𝓝 (Real.sqrt (1 + ‖u t‖ ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp ((hu.continuousAt.tendsto.norm.pow 2).const_add 1)
  have hfac : Tendsto (fun s => 2 / (Real.sqrt (1 + ‖u s‖ ^ 2) * Real.sqrt (1 + ‖u t‖ ^ 2)))
      (𝓝[≠] t) (𝓝 (2 / (1 + ‖u t‖ ^ 2))) := by
    have hne : Real.sqrt (1 + ‖u t‖ ^ 2) * Real.sqrt (1 + ‖u t‖ ^ 2) ≠ 0 := by positivity
    have hh := (tendsto_const_nhds (x := (2 : ℝ))).div (hsq.mul_const _) hne
    rw [Real.mul_self_sqrt (by positivity)] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hchord (a b : ℂ) : ‖S a - S b‖ =
      2 * ‖a - b‖ / (Real.sqrt (1 + ‖a‖ ^ 2) * Real.sqrt (1 + ‖b‖ ^ 2)) := by
    rw [← dist_eq_norm,NoWanderingDomains.dist_stereoEmbed_eq_sphericalDist]
    rfl
  have hev : (fun s => ‖slope (S ∘ u) t s‖) =ᶠ[𝓝[≠] t]
      fun s => 2 / (Real.sqrt (1 + ‖u s‖ ^ 2) * Real.sqrt (1 + ‖u t‖ ^ 2)) * ‖slope u t s‖ := by
    filter_upwards with s
    simp only [slope_def_module,Function.comp_apply,norm_smul,norm_inv,Real.norm_eq_abs]
    rw [hchord]
    ring
  have h3 := (hfac.mul h2).congr' hev.symm
  have heq := tendsto_nhds_unique h1 h3
  change ‖deriv (S ∘ u) t‖ = _
  rw [hg.deriv]
  change ‖(fderiv ℝ S (u t)) (deriv u t)‖ = _
  rw [heq]
  ring

/-- Holomorphic composition along a genuine real curve has exactly the
spherical pullback speed; the sphere normalization keeps the factor two. -/
theorem norm_deriv_stereoEmbed_holomorphic_curve {f : ℂ → ℂ} {γ : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (γ t)) (hγ : DifferentiableAt ℝ γ t) :
    ‖deriv (fun s => NoWanderingDomains.stereoEmbed (f (γ s) : OnePoint ℂ)) t‖ =
      (2 * ‖deriv f (γ t)‖ / (1 + ‖f (γ t)‖ ^ 2)) * ‖deriv γ t‖ := by
  have hcomp : HasDerivAt (fun s => f (γ s)) (deriv γ t • deriv f (γ t)) t := hf.hasDerivAt.scomp t hγ.hasDerivAt
  rw [norm_deriv_stereoEmbed_coe_curve hcomp.differentiableAt,hcomp.deriv,norm_smul]
  ring

/-- Actual circular-arc spherical speed, with multiplicity along the
parametrization rather than Hausdorff measure of the image set. -/
theorem norm_deriv_stereoEmbed_holomorphic_circle {f : ℂ → ℂ} (c : ℂ) (r t : ℝ)
    (hf : DifferentiableAt ℂ f (circleMap c r t)) :
    ‖deriv (fun s => NoWanderingDomains.stereoEmbed (f (circleMap c r s) : OnePoint ℂ)) t‖ =
      |r| * (2 * ‖deriv f (circleMap c r t)‖ / (1 + ‖f (circleMap c r t)‖ ^ 2)) := by
  rw [norm_deriv_stereoEmbed_holomorphic_curve hf (hasDerivAt_circleMap c r t).differentiableAt,
    (hasDerivAt_circleMap c r t).deriv,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one,mul_comm]
end MCWDClassification

