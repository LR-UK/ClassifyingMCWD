module
public import MCWDClassification.MeromorphicTargetLineLayerIncidence
public import MCWDClassification.FiniteRelativeBoundaryEdgePartition
public import MCWDClassification.ActualWeightedLayerBoundarySupport
@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology BigOperators ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version: no target PolygonalCircle premise.
 Every canonical layer on the SAME actual cut has its exact relative
frontier, away from retained vertices, equal to a selected subfamily of ANY
compatible actual finite physical subdivision. Local incidence and support
are derived from the map; no layer boundary decomposition is an input.
This is set-level geometry and does not merge the two banks of a slit. -/
theorem forwardComponent_canonical_layer_finite_edge_frontier_of_target_lines :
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
    let S := f.representative '' frontier C
    let v := MCWDClassification.fibreMultiplicity f.representative C
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
      ∀ (V : Finset S) (F : Finset (Set S)),
      (∀ y : S,y.val ∈ E → y ∈ V) → (⋃ A ∈ F,A) = univ →
      (∀ A ∈ F,IsPreconnected (A \ (V : Set S))) →
      (∀ A ∈ F,
        ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ Ω ∨
        ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ frontier Ω) →
      ∀ m : ℕ,∃ G : Finset (Set S),G ⊆ F ∧
        (frontier (Ω ∩ {x | (m : ℕ∞) ≤ v x}) ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
          ⋃ A ∈ G,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ∧
        ∀ A ∈ G,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆
          frontier (Ω ∩ {x | (m : ℕ∞) ≤ v x}) ∩ Ω := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := f.representative '' frontier C
  let v := MCWDClassification.fibreMultiplicity f.representative C
  obtain ⟨E,hE,hseam,hinc⟩ :=
    f.forwardComponent_canonical_layer_frontier_edge_incidence_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  refine ⟨E,hE,hseam,?_⟩
  intro V F hEV hcover hconn hrelative m
  let L := Ω ∩ {x | (m : ℕ∞) ≤ v x}
  let X := frontier L ∩ Ω
  have hXS : X ⊆ S := by
    have hh := f.forwardComponent_radial_weighted_layer_boundary_support hn hz n hΩ hΩk hΩV a R m
    exact hh.trans (image_mono inter_subset_left)
  apply MCWDClassification.finite_relative_boundary_edge_partition V F hXS hcover
  intro A hAF
  let D := (Subtype.val : S → ℂ) '' (A \ (V : Set S))
  rcases hrelative A hAF with hDΩ | hDfr
  · have hDpre : IsPreconnected D := (hconn A hAF).image _ continuous_subtype_val.continuousOn
    have hDQ : D ⊆ (S ∩ Ω) \ E := by
      intro y hy
      obtain ⟨q,hq,rfl⟩ := hy
      refine ⟨⟨q.property,hDΩ ⟨q,hq,rfl⟩⟩,?_⟩
      intro hqE
      exact hq.2 (hEV q hqE)
    rcases hinc D hDpre hDQ (m : ℕ∞) with h | h
    · left
      intro y hy
      exact ⟨h hy,hDΩ hy⟩
    · right
      apply disjoint_left.mpr
      intro y hy hyX
      exact disjoint_left.mp h hy hyX.1
  · right
    apply disjoint_left.mpr
    intro y hy hyX
    have hnot : y ∉ Ω := (hΩ.frontier_eq ▸ hDfr hy).2
    exact hnot hyX.2
end WanderingDynamics.PlaneMeromorphicMap
