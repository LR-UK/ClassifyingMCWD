module
public import MCWDClassification.SphericalCurveSpeed
public import Mathlib.Geometry.Manifold.Riemannian.Basic
@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal Manifold
namespace MCWDClassification
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
/-- Mathlib's genuine path length in a normed vector space is its speed
integral; this also applies to the existing unit-sphere embedding. -/
theorem pathELength_eq_lintegral_enorm_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) (a b : ℝ) :
    Manifold.pathELength 𝓘(ℝ,E) γ a b = ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ := by
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [mfderiv_eq_fderiv]
  rfl

/-- The actual length of a mapped spherical circular arc, with multiplicity,
is the integral of the spherical pullback density. -/
theorem pathELength_stereoEmbed_holomorphic_circle {f : ℂ → ℂ} (c : ℂ) (r a b : ℝ)
    (hf : ∀ t ∈ Ioo a b, DifferentiableAt ℂ f (circleMap c r t)) :
    Manifold.pathELength 𝓘(ℝ,EuclideanSpace ℝ (Fin 3))
      (fun t => NoWanderingDomains.stereoEmbed (f (circleMap c r t) : OnePoint ℂ)) a b =
      ENNReal.ofReal |r| * ∫⁻ t in Ioo a b,
        ENNReal.ofReal (2 * ‖deriv f (circleMap c r t)‖ / (1 + ‖f (circleMap c r t)‖ ^ 2)) := by
  rw [pathELength_eq_lintegral_enorm_deriv,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [← ofReal_norm,norm_deriv_stereoEmbed_holomorphic_circle c r t (hf t ht),ENNReal.ofReal_mul (abs_nonneg r)]
end MCWDClassification




