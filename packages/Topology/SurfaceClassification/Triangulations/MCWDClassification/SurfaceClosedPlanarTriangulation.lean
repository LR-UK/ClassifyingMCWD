module
public import MCWDClassification.SurfaceIntrinsicBoundaryIdentification
public import MCWDClassification.SurfaceTriangulation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open scoped Manifold
namespace MCWDClassification

/-- Regard a boundaryless complex-coordinate topological atlas as a
half-space atlas with every chart point in the interior. This is a C0
model conversion, not a smoothness or orientability assumption. -/
theorem exists_halfspace_atlas_of_complex_atlas
    (P : Type*) [TopologicalSpace P] [ChartedSpace ℂ P] :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) P) := by
  classical
  have hc : ∀ p : P, ∃ e : OpenPartialHomeomorph P (EuclideanHalfSpace 2), p ∈ e.source := by
    intro p
    have hb : ∀ x ∈ frontier (univ : Set P),
        ∃ e : OpenPartialHomeomorph P ℂ, x ∈ e.source ∧
          ∀ z ∈ e.source, z ∈ (univ : Set P) ↔ 0 < (e z).re := by
      intro x hx
      simp only [frontier_univ,notMem_empty] at hx
    let p0 : closure (univ : Set P) := ⟨p,by simp⟩
    obtain ⟨c,hpc,hcl,_hfr⟩ :=
      exists_closure_frontier_halfplane_coordinate univ isOpen_univ hb p0
    let q := c.trans EremenkosConjecture.complexPlaneHomeomorph.toOpenPartialHomeomorph
    have hpq : p ∈ q.source := ⟨hpc,mem_univ _⟩
    have hside : ∀ x ∈ q.source, x ∈ (univ : Set P) ↔ 0 ≤ q x 0 := by
      intro x hx
      change x ∈ (univ : Set P) ↔ 0 ≤ (c x).re
      simpa only [closure_univ] using hcl x hx.1
    obtain ⟨e,he,_hval⟩ := exists_halfspace_chart_of_ambient_partial_coordinate
      univ q hside (⟨p,mem_univ _⟩ : (univ : Set P)) hpq
    let u := Homeomorph.Set.univ P
    let e' := u.symm.toOpenPartialHomeomorph.trans e
    refine ⟨e',?_⟩
    exact ⟨mem_univ _,he⟩
  choose e he using hc
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun p => mem_range_self p }⟩

/-- The already checked compact-surface triangulation applies to the
actual compact boundaryless filling described by its planar atlas.
Combinatorial vertex links remain a separate certificate. -/
theorem exists_finite_geometric_complex_of_compact_planar_atlas
    (P : Type*) [TopologicalSpace P] [T2Space P] [ConnectedSpace P] [CompactSpace P]
    [ChartedSpace ℂ P] :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ Nonempty (K.space ≃ₜ P) := by
  let : ChartedSpace (EuclideanHalfSpace 2) P :=
    Classical.choice (exists_halfspace_atlas_of_complex_atlas P)
  exact exists_finite_geometric_complex_of_compact_surface P

end MCWDClassification
#print axioms MCWDClassification.exists_halfspace_atlas_of_complex_atlas
#print axioms MCWDClassification.exists_finite_geometric_complex_of_compact_planar_atlas
