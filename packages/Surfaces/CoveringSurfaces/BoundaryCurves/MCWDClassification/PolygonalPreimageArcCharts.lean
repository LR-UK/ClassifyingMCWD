module
public import MCWDClassification.PolygonalAnalyticArcCharts
public import MCWDClassification.MeromorphicCountableCriticalValues

@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Removing finitely many other points preserves the actual analytic arc
at a point outside that finite set. -/
theorem hasRegularAnalyticArcAt_sdiff_finite {S P : Set ℂ} {z : ℂ}
    (hS : FunctionTheory.HasRegularAnalyticArcAt S z) (hP : P.Finite)
    (hzP : z ∉ P) : FunctionTheory.HasRegularAnalyticArcAt (S \ P) z := by
  have h := hasRegularAnalyticArcAt_inter_open hS hP.isClosed.isOpen_compl hzP
  have heq : Pᶜ ∩ S = S \ P := by ext w; simp [and_comm]
  simpa only [heq] using h

/-- The actual retained polygonal family supplies finite target corners
and regular analytic charts on its noncritical inverse image. Global
properness and an analytic-atlas hypothesis are not used. -/
theorem exists_polygonal_preimage_regular_arc_set
    (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (hreg : ∀ z ∈ U, f z ∈ (⋃ C ∈ s, C) → deriv f z ≠ 0) :
    ∃ P : Set ℂ, P.Finite ∧
      ∀ z ∈ (U : Set ℂ) ∩ f ⁻¹' ((⋃ C ∈ s, C) \ P),
        FunctionTheory.HasRegularAnalyticArcAt
          ((U : Set ℂ) ∩ f ⁻¹' ((⋃ C ∈ s, C) \ P)) z := by
  obtain ⟨P, hP, htarget⟩ := exists_finite_polygonal_family_corner_set s hJ hdis hcircle
  refine ⟨P, hP, ?_⟩
  intro z hz
  have harc := hasRegularAnalyticArcAt_sdiff_finite
    (htarget (f z) hz.2.1 hz.2.2) hP hz.2.2
  exact hasRegularAnalyticArcAt_restricted_preimage_noncritical U.isOpen hf hz.1
    (hreg z hz.1 hz.2.1) harc

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- For ACTUAL Fatou restrictions, avoiding the actual critical values on
the retained polygonal target frontier proves the noncritical hypothesis.
The finite corners and every inverse-image analytic chart are outputs. -/
theorem forwardComponent_polygonal_frontier_preimage_regular_arcs
    (f : PlaneMeromorphicMap) (z : ℂ) (n : ℕ) (Ω : Set ℂ)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    ∃ P : Set ℂ, P.Finite ∧
      ∀ w ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P),
        FunctionTheory.HasRegularAnalyticArcAt
          ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P)) w := by
  have hUreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hreg : ∀ w ∈ (f.forwardComponent z n : Set ℂ),
      f.representative w ∈ (⋃ C ∈ s, C) → deriv f.representative w ≠ 0 := by
    intro w hw hwT hzero
    apply disjoint_left.mp havoid (hfront.symm ▸ hwT)
    exact ⟨w, ⟨hw, hzero⟩, rfl⟩
  obtain ⟨P, hP, harcs⟩ := MCWDClassification.exists_polygonal_preimage_regular_arc_set
    (f.forwardComponent z n) f.representative (f.analyticOnNhd_regularSet.mono hUreg)
    s hJ hdis hcircle hreg
  rw [← hfront] at harcs
  exact ⟨P, hP, harcs⟩

end WanderingDynamics.PlaneMeromorphicMap
