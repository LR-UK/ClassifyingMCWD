module
public import MCWDClassification.MarkedRadialEmptyCuts
public import MCWDClassification.MeromorphicPrincipalExhaustionAreaBound
@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The exact outer-exhaustion consumer for the native weighted-mean
assembly: coefficient12 times ORIGINAL source connectivity, q=1, and
only the genuine nonempty radial cuts need a local principal proof.
Empty small cuts, both radial/target limits and whole-source area
finiteness are derived. This theorem keeps the geometric large-radius
estimate explicit; it is not an assertion that Bolsch is complete. -/
theorem forwardComponent_area_bound_of_large_radius_principal_exhaustion
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ))
    (Ω : ℕ → Set ℂ) (hΩm : Monotone Ω) (hΩo : ∀ k,IsOpen (Ω k))
    (hΩk : ∀ k,IsCompact (closure (Ω k)))
    (hΩV : ∀ k,closure (Ω k) ⊆ (f.forwardComponent z (n+1) : Set ℂ))
    (haΩ : ∀ k,f.representative a ∈ Ω k)
    (hunion : (⋃ k,connectedComponentIn
      ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω k) a) =
      (f.forwardComponent z n : Set ℂ)) (c : ℝ) (hc : 0 ≤ c) :
    let U := (f.forwardComponent z n : Set ℂ)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let σ := fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)
    (∀ k,∃ (h : ℝ) (N : Set ℝ),volume N = 0 ∧
      let W := U ∩ f.representative ⁻¹' Ω k
      let cuts := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let L := fun R : ℝ => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
      ∀ R,0 < R → R ∉ N → ‖a‖ < R → L R < ∞ →
        (∫ w in cuts R,δ w^2) ≤ 12*(∫⁻ w in Ω k,σ w).toReal*c+h*(L R).toReal) →
      (∫⁻ w in U,ENNReal.ofReal (δ w^2)) ≤
        ENNReal.ofReal ((12*c)*(∫⁻ w : ℂ,σ w).toReal) ∧
      (∫⁻ w in U,ENNReal.ofReal (δ w^2)) < ∞ := by
  dsimp only
  intro hprincipal
  let U := (f.forwardComponent z n : Set ℂ)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
  let σ := fun w : ℂ => ENNReal.ofReal (4/(1+‖w‖^2)^2)
  apply f.forwardComponent_spherical_area_bound_of_principal_exhaustion hn hz n ha Ω hΩm hΩo hΩk
    hΩV haΩ hunion (B := 12*c) (mul_nonneg (by norm_num) hc)
  intro k
  obtain ⟨h,N,hN,hp⟩ := hprincipal k
  refine ⟨1,h,N,le_rfl,hN,?_⟩
  let W := U ∩ f.representative ⁻¹' Ω k
  apply MCWDClassification.marked_radial_principal_all_radii_of_large_radii W δ ρ a N
    1 ((12*c)*(∫⁻ w in Ω k,σ w).toReal) h
    (mul_nonneg (mul_nonneg (by norm_num) hc) ENNReal.toReal_nonneg)
  intro R hR hRN haR hL
  have h := hp R hR hRN haR hL
  simpa only [one_mul,mul_right_comm (12 : ℝ) _ c] using h
end WanderingDynamics.PlaneMeromorphicMap
