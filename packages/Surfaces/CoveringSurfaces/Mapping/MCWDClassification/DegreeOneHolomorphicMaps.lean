module
public import MCWDClassification.HolomorphicFibreMultiplicity
public import MCWDClassification.SingletonFibreConformalMaps

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Weighted degree one on the target implies an actual bijection of the
plane domains. The degree assertion still has to be supplied by the
analytic mapping theorem; this lemma does not assume ordinary injectivity. -/
theorem bijOn_of_fibreMultiplicity_eq_one {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, fibreMultiplicity f U y = 1) : BijOn f U V :=
  bijOn_of_fibre_encard_one hm (fun y hy =>
    fibre_encard_eq_one_of_fibreMultiplicity_eq_one hf (hc y hy))

/-- The degree-one branch gives a conformal equivalence with exactly the
specified source, target and forward function. Tau Ceti supplies its
complex-holomorphic inverse. -/
theorem exists_conformal_equivalence_of_fibreMultiplicity_eq_one
    {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, fibreMultiplicity f U y = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = V ∧
      (e : ℂ → ℂ) = f ∧ DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm V :=
  exists_conformal_equivalence_of_fibre_encard_one hU hf hm (fun y hy =>
    fibre_encard_eq_one_of_fibreMultiplicity_eq_one (hf.analyticOnNhd hU) (hc y hy))

/-- The same equivalence in the open-submanifold interface used by the
intrinsic hyperbolic geometry. -/
theorem exists_holomorphic_homeomorph_of_fibreMultiplicity_eq_one
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, fibreMultiplicity f U y = 1) :
    ∃ e : U ≃ₜ V, (∀ x, (e x : ℂ) = f x) ∧
      MDifferentiable (M := U) (M' := V) 𝓘(ℂ) 𝓘(ℂ) e ∧
      MDifferentiable (M := V) (M' := U) 𝓘(ℂ) 𝓘(ℂ) e.symm :=
  exists_holomorphic_homeomorph_of_fibre_encard_one U V hf hm (fun y hy =>
    fibre_encard_eq_one_of_fibreMultiplicity_eq_one
      (hf.analyticOnNhd U.isOpen) (hc y hy))

/-- Weighted degree one also excludes every critical point. -/
theorem totalRamification_eq_zero_of_fibreMultiplicity_eq_one
    {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (hc : ∀ y ∈ V, fibreMultiplicity f U y = 1) : totalRamification f U = 0 := by
  apply (totalRamification_eq_zero_iff_deriv_ne_zero (hf.analyticOnNhd hU)).mpr
  intro z hz
  exact TauCeti.deriv_ne_zero_of_injOn hf hU
    (bijOn_of_fibreMultiplicity_eq_one (hf.analyticOnNhd hU) hm hc).injOn hz

end MCWDClassification
