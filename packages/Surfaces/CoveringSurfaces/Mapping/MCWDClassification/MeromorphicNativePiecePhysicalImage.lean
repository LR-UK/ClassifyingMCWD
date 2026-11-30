module
public import MCWDClassification.MeromorphicTargetLinePhysicalImage
public import MCWDClassification.PolygonalNetworkCellAnalyticFrontiers
public import MCWDClassification.NetworkPieceCellComponentIdentity
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME native source-piece frontier and its WHOLE physical image
are regular analytic off DERIVED finite exceptional sets. Input finite
circle intersections are the ordinary simultaneous good-radius data.
All target-cell arc germs and extending lines are constructed from the
original polygonal network; no cell PolygonalCircle or source analytic
atlas is assumed. -/
theorem forwardComponent_native_piece_physical_image_regular_off_finite
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A))
    (hAavoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0)
    (hfinite : ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
      ∃ T E : Set ℂ,T.Finite ∧ E.Finite ∧ f.representative '' T ⊆ E ∧
        (∀ v ∈ frontier D,v ∉ T → FunctionTheory.HasRegularAnalyticArcAt (frontier D) v) ∧
        (∀ y ∈ f.representative '' frontier D,y ∉ E →
          FunctionTheory.HasRegularAnalyticArcAt (f.representative '' frontier D) y) ∧
        ∀ y ∈ (f.representative '' frontier D) ∩ Δ,y ∉ E →
          FunctionTheory.HasRegularAnalyticArcAt ((f.representative '' frontier D) ∩ Δ) y := by
  classical
  dsimp only
  intro x hx
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : H.symm '' (H '' A i) = A i := H.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image H.symm.continuous)).isClosed
  have hK : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  have hΔ : IsOpen Δ := (hΩ.sdiff hK).connectedComponentIn
  have hsub : Δ ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔk : IsCompact (closure Δ) :=
    hΩk.of_isClosed_subset isClosed_closure (closure_mono hsub)
  have hΔV : closure Δ ⊆ f.forwardComponent z (n+1) := (closure_mono hsub).trans hΩV
  have hΔavoid : Disjoint (frontier Δ)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)) := by
    apply disjoint_left.mpr
    intro v hv hcv
    rcases MCWDClassification.cut_cell_frontier_subset_original_network hΩ hK
      (f.representative x) hv with hv | hv
    · exact disjoint_left.mp havoid hv hcv
    · obtain ⟨i,hvi⟩ := mem_iUnion.mp hv
      exact disjoint_left.mp (hAavoid i) hvi hcv
  obtain ⟨L,hcover,hreg⟩ := MCWDClassification.polygonal_network_cells_extending_analytic_lines
    hΩ s hfront hcircle A p q hpoly harc
  have hid := f.forwardComponent_radial_network_piece_eq_cell_radial_component
    hn hz n Ω hΩk hΩV a R (⋃ i,A i) x hx
  obtain ⟨P,hP,_hends,hArcs⟩ := MCWDClassification.polygonal_network_cells_finite_analytic_frontiers
    hΩ s hJ hdis hfront hcircle A p q hpoly harc hinterior hpair
  have hUreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro v hv
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hv) 0
  have hSpull : ∀ v ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' (frontier Δ \ P),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Δ \ P)) v := by
    intro v hv
    have hd : deriv f.representative v ≠ 0 := by
      intro hzero
      exact disjoint_left.mp hΔavoid hv.2.1 ⟨v,⟨hv.1,hzero⟩,rfl⟩
    exact MCWDClassification.hasRegularAnalyticArcAt_restricted_preimage_noncritical
      (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hUreg) hv.1 hd
      (hArcs (f.representative x) (f.representative v) hv.2.1 hv.2.2).2
  have hh := f.forwardComponent_radial_cut_physical_image_regular_off_finite_of_target_lines
    hn hz n hΔ hΔk hΔV L (hcover (f.representative x)) hreg P hP hSpull
    hΔavoid x hR hcritical (hfinite (f.representative x))
  dsimp only at hh hid
  rw [←hid] at hh
  exact hh
end WanderingDynamics.PlaneMeromorphicMap
