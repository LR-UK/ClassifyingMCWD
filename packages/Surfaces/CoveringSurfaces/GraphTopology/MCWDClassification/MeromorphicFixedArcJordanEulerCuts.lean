module
public import MCWDClassification.MeromorphicFixedArcTransverseRadii
public import MCWDClassification.MeromorphicJordanCutEuler

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open DifferentialGeometry.Homology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME actual cofinal Jordan/Euler length-area cuts may simultaneously
be chosen transverse to the FULL preimages of any finite family of fixed
regular analytic target arcs, avoiding their finitely many endpoints.
Each intersection with the cutting circle is finite. All source charts,
nullity, transversality and finiteness are derived; this theorem does not
select the target crosscuts or assume a finite dual graph/Euler inequality. -/
theorem forwardComponent_fixed_arcs_jordan_length_area_euler_cuts
    (𝕜 : Type) [Field 𝕜]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (arcs : Finset (Set ℂ)) (P : Set ℂ) (hP : P.Finite)
    (hclosed : ∀ A ∈ arcs, IsClosed A)
    (hsub : ∀ A ∈ arcs, A ⊆ closure Ω)
    (harcs : ∀ A ∈ arcs, ∀ y ∈ A \ P,
      FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoidArcs : ∀ A ∈ arcs, Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := fun r => connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral ((frontier (C r) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in C r, δ w ^ 2
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      (∀ k, ∀ A ∈ arcs,
        ((U ∩ f.representative ⁻¹' A) ∩ sphere 0 (r k)).Finite ∧
        ∀ p ∈ (U ∩ f.representative ⁻¹' A) ∩ sphere 0 (r k),
          f.representative p ∉ P ∧
          MCWDClassification.RadialTransverseAnalyticArcAt
            (U ∩ f.representative ⁻¹' (A \ P)) p) ∧
      ∀ᶠ k in atTop, ∃ J : Finset (Set ℂ),
        (⋃ B ∈ J, B) = frontier (C (r k)) ∧
        (∀ B ∈ J, TauCeti.IsJordanCurve B) ∧
        (∀ B ∈ J, ∀ D ∈ J, B ≠ D → Disjoint B D) ∧
        IsOpen (C (r k)) ∧ IsConnected (C (r k)) ∧ IsCompact (closure (C (r k))) ∧
        MCWDClassification.sphereConnectivity (C (r k)) = (J.card : ℕ∞) ∧
        finiteHomologyType 𝕜 (TopCat.of ↥(closure (C (r k)))) ∧
        eulerChar 𝕜 (TopCat.of ↥(closure (C (r k)))) = 2 - (J.card : ℤ) := by
  obtain ⟨B,hB,_,htrans⟩ :=
    f.forwardComponent_finite_target_arcs_null_transverse_radii hn hz n hΩk hΩV
      arcs P hP hclosed hsub harcs havoidArcs
  obtain ⟨r,hr,htop,hlim,heuler⟩ :=
    f.forwardComponent_jordan_length_area_euler_cuts 𝕜 hn hz n hΩ hΩc hΩk hΩV ha
      s hJ hdis hfront hcircle havoid (N ∪ B) (measure_union_null hN hB)
  refine ⟨r,fun k => ⟨(hr k).1,fun h => (hr k).2.1 (Or.inl h),(hr k).2.2⟩,
    htop,hlim,?_,heuler⟩
  intro k A hA
  exact htrans (r k) (fun h => (hr k).2.1 (Or.inr h)) A hA

end WanderingDynamics.PlaneMeromorphicMap
