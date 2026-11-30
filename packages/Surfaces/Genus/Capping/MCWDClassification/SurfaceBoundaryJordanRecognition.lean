module
public import MCWDClassification.SurfaceDrawingComponents
public import MCWDClassification.SurfaceRealChartBoundaryGraph
public import MCWDClassification.SurfaceHalfPlaneBoundaryComponents

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped Graph
namespace MCWDClassification

/-- Every compact Hausdorff real-charted carrier is an actual finite
disjoint family of Jordan curves. The finite subdivision and cycle
parametrizations are constructed, without an ambient plane assumption. -/
theorem exists_surface_disjoint_jordan_family_of_compact_real_charts
    (K : Type*) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (hcharts : ∀ x : K, ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source) :
    ∃ J : Finset (Set K), (⋃ C ∈ J, C) = univ ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  classical
  by_cases hn : Nonempty K
  · let : Nonempty K := hn
    obtain ⟨G,d,hfin,hdraw,hcarrier,_,hdeg⟩ :=
      exists_surface_degree_two_drawing_of_compact_real_charts K hcharts ∅
    let : G.Finite := hfin
    obtain ⟨J,hcover,hJordan,hdis⟩ :=
      hdraw.exists_disjoint_jordan_family_of_degree_two hdeg
    exact ⟨J,hcover.trans hcarrier,hJordan,hdis⟩
  · let : IsEmpty K := ⟨fun x => hn ⟨x⟩⟩
    refine ⟨∅,?_,by simp,by simp⟩
    ext x
    exact isEmptyElim x

/-- Recognize the actual geometric frontier of a compact bordered core
as a finite disjoint family of embedded circles in its original ambient
surface. Auxiliary chart circles are not counted as boundary components. -/
theorem exists_frontier_disjoint_jordan_family_of_compact_halfplane_boundary
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hcpt : IsCompact (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    ∃ J : Finset (Set X), (⋃ C ∈ J, C) = frontier S ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) := by
  classical
  let K := frontier S
  let : ChartedSpace ℝ K :=
    Classical.choice (exists_chartedSpace_frontier_of_boundary_halfplane_coordinates S hboundary)
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (hcpt.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  obtain ⟨J,hcover,hJordan,hdis⟩ :=
    exists_surface_disjoint_jordan_family_of_compact_real_charts K
      (fun x => ⟨chartAt ℝ x,mem_chart_source ℝ x⟩)
  let J' := J.image (fun C => (Subtype.val : K → X) '' C)
  refine ⟨J',?_,?_,?_⟩
  · have hu : (⋃ C ∈ J', C) = (Subtype.val : K → X) '' (⋃ C ∈ J, C) := by
      ext x
      simp only [J',Finset.mem_image,mem_iUnion,exists_prop,mem_image]
      aesop
    rw [hu,hcover,image_univ,Subtype.range_coe_subtype]
    rfl
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact (hJordan D hD).image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  · intro C hC D hD hne
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
    have hAB : A ≠ B := fun h => hne (congrArg (fun C => (Subtype.val : K → X) '' C) h)
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
    have hab := Subtype.val_injective (hax.trans hbx.symm)
    exact Set.disjoint_left.mp (hdis A hA B hB hAB) ha (hab.symm ▸ hb)

#print axioms exists_surface_disjoint_jordan_family_of_compact_real_charts
#print axioms exists_frontier_disjoint_jordan_family_of_compact_halfplane_boundary
end MCWDClassification
