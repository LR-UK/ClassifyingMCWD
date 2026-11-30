module
public import MCWDClassification.ConnectivitySequences
public import MCWDClassification.DegreeOneHolomorphicMaps
public import MCWDClassification.ZeroRamificationCoverings

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                      
                                                                          
                                                                       
                                                                 -/
theorem exists_conformal_equivalence_of_equal_connectivity_riemannHurwitz
    {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hm : MapsTo f U V)
    (k degree ramification : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ degree)
    (hRH : (k : ℤ) - 2 = (degree : ℤ) * ((k : ℤ) - 2) + ramification)
    (hdegree : ∀ y ∈ V, fibreMultiplicity f U y = (degree : ℕ∞)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = V ∧
      (e : ℂ → ℂ) = f ∧ DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm V := by
  obtain ⟨hdegree1, _⟩ := degree_one_of_equal_connectivity_riemannHurwitz
    k degree ramification hk hd hRH
  apply exists_conformal_equivalence_of_fibreMultiplicity_eq_one hU hf hm
  intro y hy
  simpa only [hdegree1, Nat.cast_one] using hdegree y hy

/-- For equal connectivity two, the finite proper Riemann–Hurwitz branch
has zero ramification, and hence the actual restriction is a covering with
unit hyperbolic distortion. The finite proper identity itself remains a
separate obligation of the Bolsch analytic mapping theorem. -/
theorem covering_and_unit_distortion_of_connectivity_two_riemannHurwitz
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (degree ramification : ℕ)
    (hRH : (2 : ℤ) - 2 = (degree : ℤ) * ((2 : ℤ) - 2) + ramification)
    (hr : totalRamification f U = (ramification : ℕ∞)) (p : DiscCover U) (q : DiscCover V) :
    IsCoveringMap (hm.restrict f U V) ∧
      ∀ x : U, hyperbolicDistortion p q (hm.restrict f U V) x = 1 := by
  have hr0 : totalRamification f U = 0 := by
    simpa only [ramification_zero_of_connectivity_two_riemannHurwitz degree ramification hRH,
      Nat.cast_zero] using hr
  exact ⟨plane_restriction_covering_of_totalRamification_eq_zero U V hm hf hp hr0,
    plane_restriction_distortion_eq_one_of_totalRamification_eq_zero U V hm hf hp hr0 p q⟩

end MCWDClassification
