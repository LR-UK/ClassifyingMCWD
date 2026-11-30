module
public import MCWDClassification.MeromorphicRadialLengthAreaSubsequence
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import MCWDClassification.BolschWeightedRadialExhaustibility

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual radial length-area subsequence simultaneously avoids
any prescribed null set and every preimage of the finite target-corner
set on the cutting circles. Corner-nullity is derived from actual compact
regular truncations, not supplied as an additional hypothesis. -/
theorem forwardComponent_radial_length_area_subsequence_avoiding_corners
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {S : Set ℂ} (hS : S.Finite)
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let δ := NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a, δ w ^ 2
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞ ∧
      Disjoint (closure W ∩ sphere (0 : ℂ) (r k)) (f.representative ⁻¹' S)) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let B := (fun w : ℂ => dist w 0) '' (closure W ∩ f.representative ⁻¹' S)
  have hB : volume B = 0 :=
    f.forwardComponent_target_corner_radii_null hn hz n Ω hΩk hΩV hS
  obtain ⟨r, hr, htop, hlim⟩ := f.forwardComponent_radial_length_area_subsequence
    hn hz n hΩ hΩk hΩV ha (N ∪ B) (measure_union_null hN hB)
  refine ⟨r, fun k => ⟨(hr k).1, fun h => (hr k).2.1 (Or.inl h),
    (hr k).2.2, ?_⟩, htop, hlim⟩
  apply disjoint_left.mpr
  intro w hw hwS
  have hhit : r k ∈ B := ⟨w, ⟨hw.1, hwS⟩, hw.2⟩
  exact (hr k).2.1 (Or.inr hhit)

end WanderingDynamics.PlaneMeromorphicMap
