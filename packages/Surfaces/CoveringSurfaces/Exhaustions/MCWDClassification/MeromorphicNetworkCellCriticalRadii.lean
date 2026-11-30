module
public import MCWDClassification.PolygonalNetworkCellAnalyticFrontiers
public import MCWDClassification.NetworkCellBoundarySupport
public import MCWDClassification.AnalyticArcCriticalRadii
public import MCWDClassification.MeromorphicCountableCriticalValues

@[expose] public section
noncomputable section
open Set Function Filter MeasureTheory Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The ORIGINAL polygonal network derives one finite target-corner set
for ALL actual cells and an actual null set of bad radial values for each
cell's full Fatou preimage frontier away from those corners. Target-cell
analyticity, source regularity and noncriticality are all derived; no
analytic atlas, countability or Sard conclusion is an input. -/
theorem forwardComponent_network_cell_null_critical_radii
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap) (z : ℂ) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,Schoenflies.IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    ∃ P : Set ℂ,P.Finite ∧ ∀ c : ℂ,
      let Δ := connectedComponentIn (Ω \ ⋃ i,A i) c
      let S := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Δ \ P)
      ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
        ∀ R : ℝ,R ∉ N → ∀ v ∈ S,‖v‖ = R →
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (t : ℝ),
            v ∈ e.source ∧ AnalyticOnNhd ℂ e e.source ∧
            AnalyticOnNhd ℂ e.symm e.target ∧
            (∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0) ∧
            (t : ℂ)*Complex.I ∈ e.target ∧ e.symm ((t : ℂ)*Complex.I) = v ∧
            DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ∧
            deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0 := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨P,hP,_hends,hArcs⟩ := MCWDClassification.polygonal_network_cells_finite_analytic_frontiers
    hΩ s hJ hdis hfront hPoly A p q hpoly harc hinterior hpair
  refine ⟨P,hP,?_⟩
  intro c
  let U := (f.forwardComponent z n : Set ℂ)
  let K := ⋃ i,A i
  let Δ := connectedComponentIn (Ω \ K) c
  let S := U ∩ f.representative ⁻¹' (frontier Δ \ P)
  have hAc (i : ι) : IsClosed (A i) := by
    have he : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←he]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hAc
  have havoidΔ : Disjoint (frontier Δ) (MCWDClassification.planeCriticalValues f.representative U) := by
    apply disjoint_left.mpr
    intro y hy hcrit
    rcases MCWDClassification.cut_cell_frontier_subset_original_network hΩ hK c hy with h | h
    · exact disjoint_left.mp havoidBoundary h hcrit
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (havoid i) hi hcrit
  have hUreg : U ⊆ f.regularSet := by
    intro v hv
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hv) 0
  have hS : ∀ v ∈ S,FunctionTheory.HasRegularAnalyticArcAt S v := by
    intro v hv
    have htarget := (hArcs c (f.representative v) hv.2.1 hv.2.2).2
    have hd : deriv f.representative v ≠ 0 := by
      intro hzero
      exact disjoint_left.mp havoidΔ hv.2.1 ⟨v,⟨hv.1,hzero⟩,rfl⟩
    exact MCWDClassification.hasRegularAnalyticArcAt_restricted_preimage_noncritical
      (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hUreg) hv.1 hd htarget
  exact MCWDClassification.exists_null_critical_radii_of_regular_analytic_arcs hS

end WanderingDynamics.PlaneMeromorphicMap
