module
public import MCWDClassification.FiniteJordanTriangleAttachments
public import MCWDClassification.SurfaceBoundaryJordanRecognition

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- The actual frontier circles, regarded inside the compact core itself,
form a finite disjoint Jordan family covering exactly its geometric boundary. -/
theorem exists_core_frontier_jordan_family
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hcpt : IsCompact (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re) :
    ∃ J : Finset (Set (closure S)),
      (⋃ C ∈ J, C) = {x : closure S | x.val ∈ frontier S} ∧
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
  let inc : K → closure S := fun x => ⟨x.val,frontier_subset_closure x.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hinj : Injective inc := fun a b h =>
    Subtype.ext (congrArg (fun x : closure S => x.val) h)
  let J' := J.image (fun C => inc '' C)
  refine ⟨J',?_,?_,?_⟩
  · have hu : (⋃ C ∈ J', C) = inc '' (⋃ C ∈ J, C) := by
      ext x
      simp only [J',Finset.mem_image,mem_iUnion,exists_prop,mem_image]
      aesop
    rw [hu,hcover,image_univ]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact (hJordan D hD).image hinc.continuousOn hinj.injOn
  · intro C hC D hD hne
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hD
    have hAB : A ≠ B := fun h => hne (congrArg (fun C => inc '' C) h)
    apply Set.disjoint_left.mpr
    rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
    have hab := hinj (hax.trans hbx.symm)
    exact Set.disjoint_left.mp (hdis A hA B hB hAB) ha (hab.symm ▸ hb)

/-- Construct the actual finite disk gluing on every geometric boundary
circle of the specified compact connected core, with its exact Euler count.
The closed boundaryless manifold and numerical genus certificates are not
assumed here and must still be established from the local seam charts. -/
theorem exists_actual_core_frontier_triangle_attachments
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (hcpt : IsCompact (closure S)) (hconn : IsConnected (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hH : finiteHomologyType ℚ (TopCat.of (closure S))) :
    ∃ J : Finset (Set (closure S)),
      (⋃ C ∈ J, C) = {x : closure S | x.val ∈ frontier S} ∧
      (∀ C ∈ J, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ J, ∀ D ∈ J, C ≠ D → Disjoint C D) ∧
      ∃ (P : TopCat) (i : TopCat.of (closure S) ⟶ P),
        JordanTriangleAttachments (TopCat.of (closure S)) P i J.toList ∧
        IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
        finiteHomologyType ℚ P ∧
        eulerChar ℚ P = eulerChar ℚ (TopCat.of (closure S)) + (J.card : ℤ) := by
  classical
  let : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hcpt
  let : ConnectedSpace (closure S) := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨J,hcover,hJordan,hdis⟩ := exists_core_frontier_jordan_family S hcpt hboundary
  have hlist : ∀ C ∈ J.toList, TauCeti.IsJordanCurve C := by
    intro C hC
    exact hJordan C (by simpa using hC)
  obtain ⟨P,i,hsteps,hi,hPc,hPt,hPn,hPh,hPe⟩ :=
    exists_finite_jordan_triangle_attachments (TopCat.of (closure S)) J.toList hlist hH
  refine ⟨J,hcover,hJordan,hdis,P,i,hsteps,hi,hPc,hPt,hPn,hPh,?_⟩
  simpa only [Finset.length_toList] using hPe

end MCWDClassification
#print axioms MCWDClassification.exists_core_frontier_jordan_family
#print axioms MCWDClassification.exists_actual_core_frontier_triangle_attachments
