module
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
open Set Filter Topology InnerProductSpace
noncomputable section
namespace MCWDClassification

/-- The identity-theorem step at source line 1137. A local affine relation
between harmonic functions extends across their connected plane domain.
The local relation must still be obtained from the regular-point argument. -/
theorem harmonic_affine_eqOn_of_local_eq {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hU : IsPreconnected U) {x : ℂ} (hx : x ∈ U) (a b : ℝ)
    (hloc : v =ᶠ[𝓝 x] (fun z => a * u z + b)) :
    EqOn v (fun z => a * u z + b) U := by
  have huA : AnalyticOnNhd ℝ u U := fun z hz => HarmonicAt.analyticAt (hu z hz)
  have hvA : AnalyticOnNhd ℝ v U := fun z hz => HarmonicAt.analyticAt (hv z hz)
  have hAff : AnalyticOnNhd ℝ (fun z => a * u z + b) U :=
    (analyticOnNhd_const.mul huA).add analyticOnNhd_const
  exact hvA.eqOn_of_preconnected_of_eventuallyEq hAff hU hx hloc

end MCWDClassification
