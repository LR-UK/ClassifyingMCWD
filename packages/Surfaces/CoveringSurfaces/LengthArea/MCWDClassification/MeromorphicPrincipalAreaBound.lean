module
public import MCWDClassification.AhlforsCofinalAreaLimit
public import MCWDClassification.MeromorphicCofinalRadialAreaLimit
public import MCWDClassification.MeromorphicRadialLengthAreaSubsequence
@[expose] public section
noncomputable section
open Set Function MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Apply the proved length/area selection and cofinal area exhaustion to
the ACTUAL original circleL boundary term. A genuine pointwise principal
estimate is the explicit remaining geometric input, NOT asserted here.
Once supplied it bounds the whole marked-preimage area, without properness,
area integrability, preselected cutoffs or an assumed boundary-ratio limit. -/
theorem forwardComponent_marked_area_bound_of_principal_estimate
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {q C h : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let G := connectedComponentIn W a
    let cuts := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let L := fun R : ℝ => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
    let I := fun R : ℝ => ∫ w in cuts R,δ w ^ 2
    (∀ R,0 < R → R ∉ N → L R < ∞ → q * I R ≤ C + h * (L R).toReal) →
      (∀ R,q * I R ≤ C) ∧ (∫⁻ w in G,ENNReal.ofReal (δ w ^ 2)) ≤ ENNReal.ofReal (C/q) := by
  dsimp only
  intro hprincipal
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let cuts := fun R => connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
  let L := fun R : ℝ => TauCeti.circleLIntegral ((frontier (cuts R) ∩ W).indicator ρ) 0 R
  let I := fun R : ℝ => ∫ w in cuts R,δ w ^ 2
  obtain ⟨r,hr,htop,hrel⟩ := f.forwardComponent_radial_length_area_subsequence hn hz n hΩ hΩk hΩV ha N hN
  have hI : Monotone I := (f.forwardComponent_compact_target_radial_area_monotone hn hz n Ω hΩk hΩV a).2
  have hbound : ∀ R,q * I R ≤ C :=
    MCWDClassification.area_bound_of_cofinal_relative_principal_estimate hI htop hq hC hrel
      (Eventually.of_forall (fun k => hprincipal (r k) (hr k).1 (hr k).2.1 (hr k).2.2))
  refine ⟨hbound,?_⟩
  rw [f.forwardComponent_cofinal_radial_area_iSup hn hz n hΩ hΩk hΩV ha htop]
  apply iSup_le
  intro k
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hbound (r k)))
end WanderingDynamics.PlaneMeromorphicMap
