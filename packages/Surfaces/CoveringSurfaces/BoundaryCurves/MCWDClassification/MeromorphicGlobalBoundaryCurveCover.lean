module
public import MCWDClassification.PolygonalExtendingAnalyticLines
public import MCWDClassification.MeromorphicNoncriticalCutFrontier

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The ENTIRE actual radial cut frontier, including all polygon and circle
corners, is covered by a CONSTRUCTED finite family of genuine extending
analytic curves. These are the cutting circle and pullbacks of the actual
polygon edges' whole affine lines. With the selected noncritical circle,
all pieces are compact after intersection with the actual frontier and
regular at EVERY such point. No source curve/fragment cover is assumed. -/
theorem forwardComponent_radial_cut_extending_curve_cover
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hfront : frontier Ω = ⋃ B ∈ s, B)
    (hcircle : ∀ B ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ), ‖p‖ = R → deriv f.representative p ≠ 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let K := frontier C
    ∃ L : Finset (Set ℂ),
      (∀ B ∈ L, IsClosed B ∧ ∀ p ∈ B, FunctionTheory.HasRegularAnalyticArcAt B p) ∧
      let S : Option L → Set ℂ := fun i => i.elim (sphere (0 : ℂ) R)
        (fun B => f.representative ⁻¹' B.val)
      IsCompact K ∧ AnalyticOnNhd ℂ f.representative K ∧
        (∀ p ∈ K, deriv f.representative p ≠ 0) ∧
        K ⊆ ⋃ i, S i ∧ (∀ i, IsCompact (K ∩ S i)) ∧
        ∀ i, ∀ p ∈ K ∩ S i, FunctionTheory.HasRegularAnalyticArcAt (S i) p := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := frontier C
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hFW := f.forwardComponent_compact_target_preimage_frontier hn hz n Ω hΩ hΩk hΩV
  have hKU : K ⊆ U := by
    intro p hp
    have hh : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp)
    exact (hclW ▸ hh).1
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_frontier
    exact frontier_subset_closure.trans (closure_minimal
      ((connectedComponentIn_subset _ _).trans (inter_subset_right.trans ball_subset_closedBall))
      isClosed_closedBall)
  have hUreg : U ⊆ f.regularSet := by
    intro p hp
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp) 0
  have hfK : AnalyticOnNhd ℂ f.representative K :=
    f.analyticOnNhd_regularSet.mono (hKU.trans hUreg)
  have hdK : ∀ p ∈ K, deriv f.representative p ≠ 0 :=
    f.forwardComponent_radial_cut_frontier_noncritical hn hz n hΩ hΩk hΩV havoid a R hcritical
  obtain ⟨L, hlines, hL⟩ := MCWDClassification.finite_polygonal_family_extending_analytic_lines s hcircle
  let S : Option L → Set ℂ := fun i => i.elim (sphere (0 : ℂ) R)
    (fun B => f.representative ⁻¹' B.val)
  refine ⟨L, hL, hK, hfK, hdK, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hpW : p ∈ W
    · exact mem_iUnion.mpr ⟨none, f.forwardComponent_target_radial_cut_relative_frontier
        hz n hΩ a R ⟨hp, hpW⟩⟩
    · have hpFW : p ∈ frontier W := by
        rw [hW.frontier_eq]
        exact ⟨closure_mono hCW (frontier_subset_closure hp), hpW⟩
      have hpt : f.representative p ∈ frontier Ω := (hFW ▸ hpFW).2
      obtain ⟨B, hBL, hpB⟩ := mem_iUnion₂.mp (hlines (hfront ▸ hpt))
      exact mem_iUnion.mpr ⟨some ⟨B, hBL⟩, hpB⟩
  · intro i
    cases i with
    | none => exact hK.inter_right isClosed_sphere
    | some B =>
        have hclosed : IsClosed (K ∩ f.representative ⁻¹' B.val) :=
          hfK.continuousOn.preimage_isClosed_of_isClosed hK.isClosed (hL B.val B.property).1
        exact hK.of_isClosed_subset hclosed inter_subset_left
  · intro i p hp
    cases i with
    | none => exact FunctionTheory.hasRegularAnalyticArcAt_sphere hR hp.2
    | some B =>
        exact MCWDClassification.hasRegularAnalyticArcAt_preimage_noncritical
          (hfK p hp.1) (hdK p hp.1) ((hL B.val B.property).2 _ hp.2)

end WanderingDynamics.PlaneMeromorphicMap
