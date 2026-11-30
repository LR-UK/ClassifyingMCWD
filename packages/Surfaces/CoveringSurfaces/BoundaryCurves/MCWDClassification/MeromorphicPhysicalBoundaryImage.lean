module
public import MCWDClassification.CompactPhysicalAnalyticImage
public import MCWDClassification.MeromorphicGlobalBoundaryCurveCover
public import MCWDClassification.RadialCutAnalyticFrontiers

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- For the SAME actual noncritical radial cut, derive finite source corner
and target overlay exceptions, and genuine regular analytic germs of the WHOLE
physical target image. No target edge, graph or image-germ equality is assumed.
Circle/frontier finiteness and noncriticality are outputs of the existing good
radius selectors; neither properness of the full map nor a target partition is used. -/
theorem forwardComponent_radial_cut_physical_image_regular_off_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s, TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s, ∀ D ∈ s, B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s, B)
    (hcircle : ∀ B ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ), ‖p‖ = R → deriv f.representative p ≠ 0)
    (hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      sphere (0 : ℂ) R).Finite) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := frontier C
    ∃ T E : Set ℂ, T.Finite ∧ E.Finite ∧ f.representative '' T ⊆ E ∧
      (∀ p ∈ K, p ∉ T → FunctionTheory.HasRegularAnalyticArcAt K p) ∧
      (∀ y ∈ f.representative '' K, y ∉ E →
        FunctionTheory.HasRegularAnalyticArcAt (f.representative '' K) y) ∧
      ∀ y ∈ (f.representative '' K) ∩ Ω, y ∉ E →
        FunctionTheory.HasRegularAnalyticArcAt ((f.representative '' K) ∩ Ω) y := by
  obtain ⟨P, hP, harcs⟩ := f.forwardComponent_polygonal_frontier_preimage_regular_arcs
    z n Ω s hJ hdis hfront hcircle havoid
  obtain ⟨T, hT, hactual⟩ := f.forwardComponent_radial_cut_frontier_analytic_off_finite
    hn hz n Ω hΩ hΩk hΩV a hR P hP harcs hfinite
  obtain ⟨L, hL, hK, hf, hd, hcover, hcompact, hregular⟩ :=
    f.forwardComponent_radial_cut_extending_curve_cover hn hz n hΩ hΩk hΩV
      s hfront hcircle havoid a hR hcritical
  obtain ⟨E, hE, hTE, _, himage⟩ := MCWDClassification.compact_analytic_image_regular_off_finite
    hK hf hd _ hcover hcompact hregular T hT hactual
  refine ⟨T, E, hT, hE, hTE, hactual, himage, ?_⟩
  intro y hy hyE
  have hh := MCWDClassification.hasRegularAnalyticArcAt_inter_open
    (himage y hy.1 hyE) hΩ hy.2
  simpa only [inter_comm Ω] using hh

/-- Inside the target, the actual mapped boundary is EXACTLY the image of
relative source frontier; every such source point lies on the original cutting
circle. Target-boundary pieces contribute no spurious interior target edges. -/
theorem forwardComponent_radial_cut_relative_image_eq
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    ((f.representative '' frontier C) ∩ Ω = f.representative '' (frontier C ∩ W)) ∧
      frontier C ∩ W ⊆ sphere (0 : ℂ) R := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hKU : frontier C ⊆ U := by
    intro p hp
    have hh : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp)
    exact (hclW ▸ hh).1
  constructor
  · apply Subset.antisymm
    · rintro y ⟨⟨p, hp, rfl⟩, hy⟩
      exact ⟨p, ⟨hp, hKU hp, hy⟩, rfl⟩
    · rintro y ⟨p, ⟨hp, hpW⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hpW.2⟩
  · exact f.forwardComponent_target_radial_cut_relative_frontier hz n hΩ a R

end WanderingDynamics.PlaneMeromorphicMap
