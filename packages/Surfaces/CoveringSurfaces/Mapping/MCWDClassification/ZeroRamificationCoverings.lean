module
public import MCWDClassification.PlaneRestrictionMaps
public import MCWDClassification.HolomorphicRamification

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual vanishing ramification sum gives an unbranched covering in
Bolsch's proper branch. Properness remains an explicit input here; the
meromorphic mapping alternatives still have to establish that input. -/
theorem plane_restriction_covering_of_totalRamification_eq_zero
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (hr : totalRamification f U = 0) : IsCoveringMap (hm.restrict f U V) := by
  have ha : AnalyticOnNhd ℂ f U := hf.analyticOnNhd U.isOpen
  exact plane_restriction_covering_of_proper U V hm hf hp
    ((totalRamification_eq_zero_iff_deriv_ne_zero ha).mp hr)

/-- The same restriction has a positive finite number of sheets, constant
on the connected target, without any normal-cover hypothesis. -/
theorem plane_restriction_finite_degree_of_totalRamification_eq_zero
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (hr : totalRamification f U = 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : V, ENat.card ((hm.restrict f U V) ⁻¹' {y}) = (d : ℕ∞) := by
  exact finite_degree_of_proper_holomorphic_localHomeomorph (X := U) (Y := V) hp
    (plane_restriction_mdifferentiable U V hm hf)
    (plane_restriction_localHomeomorph U V hm hf
      ((totalRamification_eq_zero_iff_deriv_ne_zero (hf.analyticOnNhd U.isOpen)).mp hr))

/-- The geometric consequence of the zero-ramification branch is unit
intrinsic hyperbolic distortion at every point of the entire domain. -/
theorem plane_restriction_distortion_eq_one_of_totalRamification_eq_zero
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (hr : totalRamification f U = 0) (p : DiscCover U) (q : DiscCover V) (x : U) :
    hyperbolicDistortion p q (hm.restrict f U V) x = 1 := by
  exact hyperbolicDistortion_eq_one_of_covering p q
    (plane_restriction_mdifferentiable U V hm hf)
    (plane_restriction_covering_of_totalRamification_eq_zero U V hm hf hp hr) x

end MCWDClassification
