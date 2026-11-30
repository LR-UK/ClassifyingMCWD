module
public import MCWDClassification.MeromorphicTargetLineLayerPlaques
public import MCWDClassification.ConnectedEdgeFrontierIncidence
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology BigOperators ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version: no target PolygonalCircle premise.
 On every preconnected subset of the SAME good physical image, each
canonical layer frontier contains the whole subset or misses it entirely.
The finite exception and local occupied-side geometry are DERIVED from the
actual cut. No constant-incidence or layer boundary graph premise occurs. -/
theorem forwardComponent_canonical_layer_frontier_edge_incidence_of_target_lines :
    ∀
    (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L : Finset (Set ℂ)) (_hcover : frontier Ω ⊆ ⋃ B ∈ L,B)
    (_hL : ∀ B ∈ L,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P₀ : Set ℂ) (_hP₀ : P₀.Finite)
    (_harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P₀),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P₀)) p)
    (_havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (_ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {R : ℝ} (_hR : 0 < R) (_haR : ‖a‖ < R)
    (_hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (_hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere 0 R).Finite)
    (J : Finset (Set ℂ)) (_hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (_hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (_hfront : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) = ⋃ A ∈ J,A),
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let v := MCWDClassification.fibreMultiplicity f.representative C
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
      ∀ D : Set ℂ,IsPreconnected D → D ⊆ ((f.representative '' frontier C) ∩ Ω) \ E →
      ∀ level : ℕ∞,
        D ⊆ frontier (Ω ∩ {x | level ≤ v x}) ∨ Disjoint D (frontier (Ω ∩ {x | level ≤ v x})) := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let v := MCWDClassification.fibreMultiplicity f.representative C
  obtain ⟨_N,_hN,E,hE,hseam,hfamilies⟩ :=
    f.forwardComponent_canonical_layer_local_boundary_geometry_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  refine ⟨E,hE,hseam,?_⟩
  intro D hD hDQ level
  apply MCWDClassification.frontier_incidence_constant_on_preconnected_edge hD
    (fun x hx => (hDQ hx).1.1)
  intro x hx
  obtain ⟨hB,σ,P,hPΩ,hLc,hRc,hleft,hright,hedge,hgeo⟩ :=
    hfamilies x (hDQ hx).1 (hDQ hx).2
  let := hB.fintype
  refine ⟨P.neighborhood,P.neighborhood_open,P.mem_neighborhood,?_⟩
  have hh := (hgeo level).2
  split_ifs at hh with h
  · exact Or.inl hh
  · exact Or.inr hh
end WanderingDynamics.PlaneMeromorphicMap
