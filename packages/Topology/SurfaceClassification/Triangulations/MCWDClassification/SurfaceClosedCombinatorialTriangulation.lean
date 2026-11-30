module
public import MCWDClassification.SurfaceAmbientChartGerms
public import MCWDClassification.SurfaceLocalSurfaceLinkPort

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- The existing geometric vertex-link theorem gives the combinatorial
surface certificate for any finite geometric complex whose carrier is
homeomorphic to a boundaryless surface with complex-coordinate charts.
This uses only the topological atlas, with no orientation hypothesis. -/
theorem isCombinatorialManifold_two_of_planar_atlas
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace P] [ChartedSpace ℂ P]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (h : K.space ≃ₜ P) :
    IsCombinatorialManifold 2 K := by
  classical
  intro v hv
  have hvK : v ∈ K.space :=
    K.mem_space_iff.mpr ⟨{v},hv,subset_convexHull ℝ _ (by simp)⟩
  obtain ⟨M,U,hU,⟨ec⟩,hgerm⟩ :=
    exists_ambient_planar_chart_germ K.space h ⟨v,hvK⟩
  exact isPLSphere_one_geometricLink_of_homeomorph K hU ec hv hgerm

/-- A compact connected boundaryless topological surface has a finite
geometric triangulation with the actual closed two-manifold vertex links.
The result does not yet assert orientability or an Euler/genus comparison. -/
theorem exists_finite_combinatorial_surface_of_compact_planar_atlas
    (P : Type*) [TopologicalSpace P] [T2Space P] [ConnectedSpace P] [CompactSpace P]
    [ChartedSpace ℂ P] :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧
      IsCombinatorialManifold 2 K ∧ Nonempty (K.space ≃ₜ P) := by
  classical
  obtain ⟨V,inst,K,hfinite,hdim,⟨h⟩⟩ :=
    exists_finite_geometric_complex_of_compact_planar_atlas P
  let : Fintype V := inst
  let : Finite K.faces := hfinite.to_subtype
  exact ⟨V,inst,K,hfinite,hdim,isCombinatorialManifold_two_of_planar_atlas K h,⟨h⟩⟩

end MCWDClassification
#print axioms MCWDClassification.isCombinatorialManifold_two_of_planar_atlas
#print axioms MCWDClassification.exists_finite_combinatorial_surface_of_compact_planar_atlas
