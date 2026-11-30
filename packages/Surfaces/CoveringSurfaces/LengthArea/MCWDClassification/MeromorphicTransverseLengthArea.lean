module
public import MCWDClassification.MeromorphicPolygonalCriticalRadii
public import MCWDClassification.MeromorphicCornerAvoidingLengthArea

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ACTUAL meromorphic marked radial cuts admit a cofinal length-area
subsequence which avoids any prescribed null set, all target-corner
preimages, and every radial tangency of the target-frontier preimage.
At every frontier/cutting-circle intersection an actual analytic coordinate
and a nonzero radial derivative are constructed. No atlas, compact-piece
regularity or transversality conclusion is an assumed field. -/
theorem forwardComponent_polygonal_transverse_length_area_subsequence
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
  obtain ⟨P, hP, B, hB, _, htrans⟩ :=
    f.forwardComponent_polygonal_frontier_null_critical_radii z n Ω s hJ hdis hfront hcircle havoid
  obtain ⟨r, hr, htop, hlim⟩ :=
    f.forwardComponent_radial_length_area_subsequence_avoiding_corners hn hz n hΩ hΩk hΩV ha hP
      (N ∪ B) (measure_union_null hN hB)
  refine ⟨P, hP, r, fun k => ⟨(hr k).1, fun h => (hr k).2.1 (Or.inl h),
    (hr k).2.2.1⟩, htop, hlim, ?_⟩
  intro k p hp
  have hpfront : p ∈ U ∩ f.representative ⁻¹' frontier Ω := by
    rw [← f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV]
    exact hp.1
  have hpP : f.representative p ∉ P := by
    intro hhit
    exact disjoint_left.mp (hr k).2.2.2 ⟨frontier_subset_closure hp.1, hp.2⟩ hhit
  have hpS : p ∈ U ∩ f.representative ⁻¹' (frontier Ω \ P) :=
    ⟨hpfront.1, hpfront.2, hpP⟩
  apply htrans (r k) (fun h => (hr k).2.1 (Or.inr h)) p hpS
  simpa only [mem_sphere, dist_zero_right] using hp.2

end WanderingDynamics.PlaneMeromorphicMap
