module
public import MCWDClassification.PolygonalNonvertexLocalGeometry
public import MCWDClassification.PolygonalJordanNeighborhoodExistence
public import MCWDClassification.AnalyticSegmentArcs

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Identify the already fixed plane coordinates with the existing real
linear isometry, so actual line segments can be transported exactly. -/
theorem complexPlaneHomeomorph_eq_orthonormalBasis :
    EremenkosConjecture.complexPlaneHomeomorph =
      Complex.orthonormalBasisOneI.repr.toHomeomorph := by
  apply Homeomorph.ext
  intro z
  change _ = Complex.orthonormalBasisOneI.repr z
  ext i
  change _ = (Complex.orthonormalBasisOneI.repr z).ofLp i
  rw [Complex.orthonormalBasisOneI_repr_apply]
  fin_cases i <;> rfl

/-- A genuine real-plane edge is a regular analytic arc in the fixed
complex-plane coordinates at each point of its open edge. -/
theorem hasRegularAnalyticArcAt_plane_segment_preimage
    {a b : Schoenflies.Plane} {z : ℂ} (hab : a ≠ b)
    (hz : EremenkosConjecture.complexPlaneHomeomorph z ∈ openSegment ℝ a b) :
    FunctionTheory.HasRegularAnalyticArcAt
      (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' segment ℝ a b) z := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  let A := Complex.orthonormalBasisOneI.repr.toLinearMap.toAffineMap
  have hA : (A : ℂ → Schoenflies.Plane) = e := by
    change (Complex.orthonormalBasisOneI.repr : ℂ → Schoenflies.Plane) =
      (EremenkosConjecture.complexPlaneHomeomorph : ℂ → Schoenflies.Plane)
    rw [complexPlaneHomeomorph_eq_orthonormalBasis]
    rfl
  have hclosed : e '' segment ℝ (e.symm a) (e.symm b) = segment ℝ a b := by
    simpa only [hA, e.apply_symm_apply] using image_segment ℝ A (e.symm a) (e.symm b)
  have hopen : e '' openSegment ℝ (e.symm a) (e.symm b) = openSegment ℝ a b := by
    simpa only [hA, e.apply_symm_apply] using image_openSegment ℝ A (e.symm a) (e.symm b)
  have hpre : e ⁻¹' segment ℝ a b = segment ℝ (e.symm a) (e.symm b) := by
    rw [← hclosed, preimage_image_eq _ e.injective]
  have hzopen : z ∈ openSegment ℝ (e.symm a) (e.symm b) := by
    change z ∈ e ⁻¹' openSegment ℝ a b at hz
    rw [← hopen, preimage_image_eq _ e.injective] at hz
    exact hz
  rw [hpre]
  exact hasRegularAnalyticArcAt_complex_segment (e.symm.injective.ne hab) hzopen

/-- Away from the finite vertices, the actual polygonal-circle carrier
has a regular analytic chart in the fixed complex-plane coordinates. -/
theorem hasRegularAnalyticArcAt_polygonalCircle_preimage
    (J : PolygonalCircle) {z : ℂ}
    (hz : EremenkosConjecture.complexPlaneHomeomorph z ∈ J.carrier)
    (hzv : EremenkosConjecture.complexPlaneHomeomorph z ∉ range J.vertex) :
    FunctionTheory.HasRegularAnalyticArcAt
      (EremenkosConjecture.complexPlaneHomeomorph ⁻¹' J.carrier) z := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨i, hi, hlocal⟩ := polygonalCircle_nonvertex_locally_one_edge J hz hzv
  have harc := hasRegularAnalyticArcAt_plane_segment_preimage (J.adjacent_ne i) hi
  apply hasRegularAnalyticArcAt_congr_nhds harc
  filter_upwards [e.continuous.continuousAt.eventually hlocal] with w hw
  exact hw.symm

/-- At a point on one member of a finite disjoint closed family, its
union has the SAME germ as that actual member. -/
theorem finite_disjoint_closed_family_locally_eq_member
    (s : Finset (Set ℂ)) (hclosed : ∀ C ∈ s, IsClosed C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    {C : Set ℂ} (hC : C ∈ s) {z : ℂ} (hz : z ∈ C) :
    ∀ᶠ w in 𝓝 z, w ∈ (⋃ D ∈ s, D) ↔ w ∈ C := by
  classical
  let O := ⋃ D : (s.erase C), (D.val : Set ℂ)
  have hO : IsClosed O := isClosed_iUnion_of_finite (fun D => hclosed D.val (Finset.mem_of_mem_erase D.property))
  have hzO : z ∉ O := by
    intro hzo
    obtain ⟨D, hzD⟩ := mem_iUnion.mp hzo
    exact disjoint_left.mp (hdis C hC D.val (Finset.mem_of_mem_erase D.property)
      (Finset.ne_of_mem_erase D.property).symm) hz hzD
  filter_upwards [hO.isOpen_compl.mem_nhds hzO] with w hw
  constructor
  · intro hwu
    obtain ⟨D, hDs, hwD⟩ := mem_iUnion₂.mp hwu
    by_cases hDC : D = C
    · exact hDC ▸ hwD
    · exact (hw (mem_iUnion.mpr ⟨⟨D, Finset.mem_erase.mpr ⟨hDC, hDs⟩⟩, hwD⟩)).elim
  · intro hwC
    exact mem_iUnion₂.mpr ⟨C, hC, hwC⟩

/-- The retained finite cyclic polygon witnesses construct a finite
exceptional vertex set outside which the WHOLE actual frontier has regular
analytic charts. No analytic-piece or corner data is assumed separately. -/
theorem exists_finite_polygonal_family_corner_set
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ P : Set ℂ, P.Finite ∧
      ∀ z ∈ (⋃ C ∈ s, C), z ∉ P →
        FunctionTheory.HasRegularAnalyticArcAt (⋃ C ∈ s, C) z := by
  classical
  let e := EremenkosConjecture.complexPlaneHomeomorph
  choose J hJc using (fun C : s => hcircle C.val C.property)
  let P := ⋃ C : s, e.symm '' range (J C).vertex
  have hP : P.Finite := finite_iUnion (fun C => (finite_range (J C).vertex).image e.symm)
  refine ⟨P, hP, ?_⟩
  intro z hz hzP
  obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp hz
  let c : s := ⟨C, hCs⟩
  have hzcarrier : e z ∈ (J c).carrier := by
    rw [hJc c]
    exact mem_image_of_mem e hzC
  have hzvertex : e z ∉ range (J c).vertex := by
    intro hv
    apply hzP
    exact mem_iUnion.mpr ⟨c, e z, hv, e.symm_apply_apply z⟩
  have harc := hasRegularAnalyticArcAt_polygonalCircle_preimage (J c) hzcarrier hzvertex
  have hpre : e ⁻¹' (J c).carrier = C := by
    rw [hJc c, preimage_image_eq _ e.injective]
  rw [hpre] at harc
  apply hasRegularAnalyticArcAt_congr_nhds harc
  filter_upwards [finite_disjoint_closed_family_locally_eq_member s
    (fun D hD => (hJ D hD).isCompact.isClosed) hdis hCs hzC] with w hw
  exact hw.symm

end MCWDClassification
