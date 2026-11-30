module
public import MCWDClassification.SurfaceFullBoundaryFillingAtlas
public import MCWDClassification.SurfaceCoreCappingBoundaryCount

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- Construct the actual finite filling of the specified compact
connected bordered core, with a boundaryless planar atlas, the original
closed embedding and the exact actual-boundary Euler increment.
Orientability and the comparison with genus remain separate. -/
theorem exists_actual_core_filling_with_planar_atlas
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (S : Set X) (hS : IsOpen S) (hcpt : IsCompact (closure S)) (hconn : IsConnected (closure S))
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    (hH : finiteHomologyType ℚ (TopCat.of (closure S))) :
    ∃ K : Finset (Set (closure S)),
      (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S} ∧
      (∀ C ∈ K, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ K, ∀ D ∈ K, C ≠ D → Disjoint C D) ∧
      K.card = Nat.card (ConnectedComponents (frontier S)) ∧
      ∃ (P : TopCat) (i : TopCat.of (closure S) ⟶ P),
        JordanTriangleAttachments (TopCat.of (closure S)) P i K.toList ∧
        IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
        Nonempty (ChartedSpace ℂ P) ∧ SecondCountableTopology P ∧ finiteHomologyType ℚ P ∧
        eulerChar ℚ P = eulerChar ℚ (TopCat.of (closure S)) +
          (Nat.card (ConnectedComponents (frontier S)) : ℤ) := by
  classical
  let : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hcpt
  let : ConnectedSpace (closure S) := isConnected_iff_connectedSpace.mp hconn
  obtain ⟨J,hcover,hJordan,hdis⟩ :=
    exists_frontier_disjoint_jordan_family_of_compact_halfplane_boundary S hcpt hboundary
  have hsub : ∀ E ∈ J, E ⊆ frontier S := by
    intro E hE x hx
    rw [← hcover]
    exact mem_iUnion.mpr ⟨E,mem_iUnion.mpr ⟨hE,hx⟩⟩
  let K := J.image (fun E => (Subtype.val : closure S → X) ⁻¹' E)
  have hKcover : (⋃ C ∈ K, C) = {x : closure S | x.val ∈ frontier S} := by
    ext x
    constructor
    · intro hx
      obtain ⟨D,hD,hxD⟩ : ∃ D, D ∈ K ∧ x ∈ D := by
        simpa only [mem_iUnion,exists_prop] using hx
      obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD
      exact hsub E hE hxD
    · intro hx
      have hxJ : x.val ∈ ⋃ E ∈ J, E := by rw [hcover]; exact hx
      obtain ⟨E,hE,hxE⟩ : ∃ E, E ∈ J ∧ x.val ∈ E := by
        simpa only [mem_iUnion,exists_prop] using hxJ
      exact mem_iUnion.mpr ⟨(Subtype.val : closure S → X) ⁻¹' E,mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨E,hE,rfl⟩,hxE⟩⟩
  have hKJordan : ∀ C ∈ K, TauCeti.IsJordanCurve C := by
    intro C hC
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hC
    exact isJordanCurve_preimage_subtype_of_subset (closure S) E (hJordan E hE)
      (fun x hx => frontier_subset_closure (hsub E hE hx))
  have hKdis : ∀ C ∈ K, ∀ D ∈ K, C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hD
    have hEF : E ≠ F :=
      fun h => hne (congrArg (fun A => (Subtype.val : closure S → X) ⁻¹' A) h)
    exact Set.disjoint_left.mpr (fun _ hxE hxF => Set.disjoint_left.mp (hdis E hE F hF hEF) hxE hxF)
  have hcount := card_connectedComponents_finite_jordan_subspace_cover
    {x : closure S | x.val ∈ frontier S} K hKcover hKJordan hKdis
  have hKcount : K.card = Nat.card (ConnectedComponents (frontier S)) :=
    hcount.symm.trans (coreFrontier_connectedComponents_card S)
  have hlist : ∀ C ∈ K.toList, TauCeti.IsJordanCurve C := by
    intro C hC
    exact hKJordan C (by simpa using hC)
  obtain ⟨P,i,steps,hi,hPc,hPt,hPn,hPh,hPe⟩ :=
    exists_finite_jordan_triangle_attachments (TopCat.of (closure S)) K.toList hlist hH
  have hvalid : ∀ D ∈ K.toList, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E := by
    intro D hD
    obtain ⟨E,hE,hED⟩ := Finset.mem_image.mp (show D ∈ K from by simpa using hD)
    exact ⟨E,hE,hED.symm⟩
  have hAll : ∀ x : closure S, x.val ∈ frontier S → ∃ D ∈ K.toList, x ∈ D := by
    intro x hxf
    have hxK : x ∈ ⋃ D ∈ K, D := by rw [hKcover]; exact hxf
    obtain ⟨D,hD,hxD⟩ : ∃ D, D ∈ K ∧ x ∈ D := by
      simpa only [mem_iUnion,exists_prop] using hxK
    exact ⟨D,by simpa using hD,hxD⟩
  have hcharts := exists_chartedSpace_on_full_boundary_filling S hS J hcover hJordan hdis hboundary
    steps hvalid K.nodup_toList hAll
  let : CompactSpace P := hPc
  let : ChartedSpace ℂ P := Classical.choice hcharts
  have hsecond : SecondCountableTopology P := ChartedSpace.secondCountable_of_sigmaCompact ℂ P
  refine ⟨K,hKcover,hKJordan,hKdis,hKcount,P,i,steps,hi,hPc,hPt,hPn,hcharts,hsecond,hPh,?_⟩
  simpa only [Finset.length_toList,hKcount] using hPe

end MCWDClassification
#print axioms MCWDClassification.exists_actual_core_filling_with_planar_atlas
