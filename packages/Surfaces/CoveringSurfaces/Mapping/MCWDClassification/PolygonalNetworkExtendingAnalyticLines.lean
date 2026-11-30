module
public import MCWDClassification.PolygonalExtendingAnalyticLines
public import MCWDClassification.PolygonalArcComplexVertexData
public import MCWDClassification.PolygonalNetworkPreArcPresentation
public import MCWDClassification.NetworkCellBoundarySupport
@[expose] public section
noncomputable section
open Set Function Filter Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- Actual consecutive segments of a retained polygonal arc give a finite
whole-line cover, including every corner and both true endpoints. -/
theorem preArc_complex_extending_analytic_lines {n : ℕ} (B : PreArc n) :
    ∃ L : Finset (Set ℂ),
      EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier ⊆ ⋃ A ∈ L,A ∧
      ∀ A ∈ L,IsClosed A ∧ ∀ p ∈ A,FunctionTheory.HasRegularAnalyticArcAt A p := by
  classical
  let e := EremenkosConjecture.complexPlaneHomeomorph
  let a := fun i : Fin (n+1) => e.symm (B.vertex i.val)
  let b := fun i : Fin (n+1) => e.symm (B.vertex (i.val+1))
  let line := fun i : Fin (n+1) => {z : ℂ | ((z-a i)/(b i-a i)).im = 0}
  have hne (i : Fin (n+1)) : a i ≠ b i := e.symm.injective.ne B.vertex_ne
  refine ⟨Finset.univ.image line,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,hzi⟩ := B.mem_carrier_iff.mp hz
    let j : Fin (n+1) := ⟨i,by omega⟩
    have hzseg : z ∈ segment ℝ (a j) (b j) := by
      have hh : z ∈ e ⁻¹' segment ℝ (B.vertex i) (B.vertex (i+1)) := hzi
      rw [complexPlaneHomeomorph_preimage_segment] at hh
      exact hh
    exact mem_iUnion₂.mpr ⟨line j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      complex_segment_subset_affine_line (hne j) hzseg⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact complex_affine_line_closed_regular (a i) (b i) (hne i)

/-- A genuine polygonal embedded target interval has a derived finite
cover by closed extending regular analytic lines; no boundary-circle
certificate is required or asserted. -/
theorem polygonal_complex_arc_extending_analytic_lines
    {A : Set ℂ} {p q : ℂ}
    (hp : IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A))
    (ha : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph p)
      (EremenkosConjecture.complexPlaneHomeomorph q)) :
    ∃ L : Finset (Set ℂ),A ⊆ ⋃ B ∈ L,B ∧
      ∀ B ∈ L,IsClosed B ∧ ∀ z ∈ B,FunctionTheory.HasRegularAnalyticArcAt B z := by
  obtain ⟨n,B,hB,_h0,_h1⟩ := exists_preArc_of_isArcBetween ha hp
  have heq : EremenkosConjecture.complexPlaneHomeomorph ⁻¹' B.carrier = A := by
    rw [hB,preimage_image_eq _ EremenkosConjecture.complexPlaneHomeomorph.injective]
  simpa only [heq] using preArc_complex_extending_analytic_lines B

/-- ONE finite line family covers every actual cell frontier of the
original polygonal network. This uses only frontier support on the
original boundary and original cuts; it does not assert that any cell
frontier itself has a PolygonalCircle representation. -/
theorem polygonal_network_cells_extending_analytic_lines
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (s : Finset (Set ℂ)) (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hcircle : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i))) :
    ∃ L : Finset (Set ℂ),
      (∀ a,frontier (connectedComponentIn (Ω \ ⋃ i,A i) a) ⊆ ⋃ B ∈ L,B) ∧
      ∀ B ∈ L,IsClosed B ∧ ∀ z ∈ B,FunctionTheory.HasRegularAnalyticArcAt B z := by
  classical
  obtain ⟨L₀,hcov₀,hreg₀⟩ := finite_polygonal_family_extending_analytic_lines s hcircle
  choose L hcov hreg using fun i => polygonal_complex_arc_extending_analytic_lines (hpoly i) (harc i)
  let F := L₀ ∪ Finset.univ.biUnion L
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : EremenkosConjecture.complexPlaneHomeomorph.symm ''
        (EremenkosConjecture.complexPlaneHomeomorph '' A i) = A i :=
      EremenkosConjecture.complexPlaneHomeomorph.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image
      EremenkosConjecture.complexPlaneHomeomorph.symm.continuous)).isClosed
  have hK : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  refine ⟨F,?_,?_⟩
  · intro a z hz
    rcases cut_cell_frontier_subset_original_network hΩ hK a hz with hz | hz
    · obtain ⟨B,hB,hzB⟩ := mem_iUnion₂.mp (hcov₀ (hfront ▸ hz))
      exact mem_iUnion₂.mpr ⟨B,Finset.mem_union_left _ hB,hzB⟩
    · obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
      obtain ⟨B,hB,hzB⟩ := mem_iUnion₂.mp (hcov i hzi)
      exact mem_iUnion₂.mpr ⟨B,Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hB⟩),hzB⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with hB | hB
    · exact hreg₀ B hB
    · obtain ⟨i,_,hBi⟩ := Finset.mem_biUnion.mp hB
      exact hreg i B hBi
end MCWDClassification
