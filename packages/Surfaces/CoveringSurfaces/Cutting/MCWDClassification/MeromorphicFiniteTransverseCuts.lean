module
public import MCWDClassification.MeromorphicTransverseLengthArea
public import MCWDClassification.TransverseArcCircleIsolation

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The actual transverse length-area cuts have FINITELY many intersections
between the full target-preimage frontier and each cutting circle. The finite
intersection assertion is proved from compactness and the actual radial
chart data, not added as an exhaustion or regularity hypothesis. -/
theorem forwardComponent_polygonal_finite_transverse_length_area_subsequence
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let δ := NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a, δ w ^ 2
    ∃ P : Set ℂ, P.Finite ∧
    let S := U ∩ f.representative ⁻¹' (frontier Ω \ P)
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      (∀ k : ℕ, (frontier W ∩ sphere (0 : ℂ) (r k)).Finite) ∧
      ∀ k : ℕ, ∀ p ∈ frontier W ∩ sphere (0 : ℂ) (r k),
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  obtain ⟨P, hP, r, hr, htop, hlim, hdata⟩ :=
    f.forwardComponent_polygonal_transverse_length_area_subsequence hn hz n hΩ hΩk hΩV ha
      s hJ hdis hfront hcircle havoid N hN
  refine ⟨P, hP, r, hr, htop, hlim, ?_, hdata⟩
  intro k
  apply MCWDClassification.compact_finite_of_radial_transverse_charts
    (S := U ∩ f.representative ⁻¹' (frontier Ω \ P))
    ((isCompact_sphere (0 : ℂ) (r k)).inter_left isClosed_frontier) (r k) inter_subset_right
  intro p hpK
  obtain ⟨e, t, hp, _, _, haxis, ht, hpt, hψ, hd⟩ := hdata k p hpK
  exact ⟨e, t, hp, haxis, ht, hpt, hψ, hd⟩

/-- Retain the GLOBAL regular-arc certificate away from the same constructed
finite target corners as well as the finite transverse circle intersections.
This supplies the actual cut-frontier subdivision with one consistent choice
of corners and radii; the certificate is derived, not a caller hypothesis. -/
theorem forwardComponent_polygonal_regular_transverse_cuts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n + 1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let δ := NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (W ∩ ball (0 : ℂ) r) a) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in connectedComponentIn (W ∩ ball (0 : ℂ) r) a, δ w ^ 2
    ∃ P : Set ℂ, P.Finite ∧
    let S := U ∩ f.representative ⁻¹' (frontier Ω \ P)
    (∀ p ∈ S, FunctionTheory.HasRegularAnalyticArcAt S p) ∧
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      (∀ k : ℕ, (frontier W ∩ sphere (0 : ℂ) (r k)).Finite) ∧
      ∀ k : ℕ, ∀ p ∈ frontier W ∩ sphere (0 : ℂ) (r k),
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  obtain ⟨P, hP, harcs⟩ := f.forwardComponent_polygonal_frontier_preimage_regular_arcs
    z n Ω s hJ hdis hfront hcircle havoid
  let S := U ∩ f.representative ⁻¹' (frontier Ω \ P)
  obtain ⟨B, hB, _, htrans⟩ :=
    MCWDClassification.exists_null_critical_radii_of_regular_analytic_arcs harcs
  obtain ⟨r, hr, htop, hlim⟩ :=
    f.forwardComponent_radial_length_area_subsequence_avoiding_corners hn hz n hΩ hΩk hΩV ha hP
      (N ∪ B) (measure_union_null hN hB)
  have hdata :
      ∀ k : ℕ, ∀ p ∈ frontier W ∩ sphere (0 : ℂ) (r k),
      ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
        p ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
        AnalyticOnNhd ℂ e.symm e.target ∧
        (∀ w ∈ e.source, w ∈ S ↔ (e w).re = 0) ∧
        (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = p ∧
        DifferentiableAt ℝ (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ∧
        deriv (fun q : ℝ => dist (e.symm ((q : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
    intro k p hp
    have hpfront : p ∈ U ∩ f.representative ⁻¹' frontier Ω := by
      rw [← f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV]
      exact hp.1
    have hpP : f.representative p ∉ P := by
      intro hhit
      exact disjoint_left.mp (hr k).2.2.2 ⟨frontier_subset_closure hp.1, hp.2⟩ hhit
    have hpS : p ∈ S := ⟨hpfront.1, hpfront.2, hpP⟩
    apply htrans (r k) (fun h => (hr k).2.1 (Or.inr h)) p hpS
    simpa only [mem_sphere, dist_zero_right] using hp.2
  refine ⟨P, hP, harcs, r, fun k => ⟨(hr k).1,
    fun h => (hr k).2.1 (Or.inl h), (hr k).2.2.1⟩, htop, hlim, ?_, hdata⟩
  intro k
  apply MCWDClassification.compact_finite_of_radial_transverse_charts
    (S := S) ((isCompact_sphere (0 : ℂ) (r k)).inter_left isClosed_frontier) (r k)
      inter_subset_right
  intro p hpK
  obtain ⟨e, t, hp, _, _, haxis, ht, hpt, hψ, hd⟩ := hdata k p hpK
  exact ⟨e, t, hp, haxis, ht, hpt, hψ, hd⟩


end WanderingDynamics.PlaneMeromorphicMap
