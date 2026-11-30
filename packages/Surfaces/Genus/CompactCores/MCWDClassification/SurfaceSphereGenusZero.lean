module
public import MCWDClassification.SurfaceSphereRecognitionPort
public import MCWDClassification.SurfaceClosedPlanarTriangulation
public import MCWDClassification.SurfaceJordanCurveEmptyInterior
public import MCWDClassification.FiniteJordanComponentCount
public import MCWDClassification.SurfaceGenusZero
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.PuncturedSurface
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.NormedBall
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology Metric
open DifferentialGeometry.Topology.PiecewiseLinear
namespace MCWDClassification

/-- Transfer the sphere's Jordan separation to the manuscript's
separating-circle convention. The off-curve pole is removed using the
existing finite-point deletion theorem for surfaces; stereographic
projection then applies the already proved planar Jordan separation. -/
theorem surfaceGenusZero_of_homeomorph_unitTwoSphere
    (P : Type) [TopologicalSpace P] [T2Space P] [ChartedSpace ℂ P]
    (e : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SurfaceGenusZero P := by
  classical
  intro C hC hc
  obtain ⟨c,hcC⟩ := hC.isConnected.nonempty
  obtain ⟨p,_,hp⟩ := exists_mem_open_not_mem_surface_jordanCurve
    C hC univ isOpen_univ ⟨c,mem_univ c⟩
  let B : TopologicalSpace.Opens P := ⟨Cᶜ,hC.isClosed.isOpen_compl⟩
  let b : B := ⟨p,hp⟩
  let : ConnectedSpace B :=
    isConnected_iff_connectedSpace.mp ⟨⟨p,hp⟩,hc⟩
  let : ChartedSpace (EuclideanHalfSpace 2) B :=
    Classical.choice (exists_halfspace_atlas_of_complex_atlas B)
  have hdel : IsConnected ({b}ᶜ : Set B) :=
    LeanEval.Topology.ClassificationOfSurfaces.Moise.isConnected_compl_finite_surface
      (finite_singleton b)
  have hpre : IsPreconnected (Cᶜ \ {p}) := by
    have hi := hdel.isPreconnected.image
      (Subtype.val : B → P) continuous_subtype_val.continuousOn
    have heq : (Subtype.val : B → P) '' ({b}ᶜ : Set B) = Cᶜ \ {p} := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,fun h => hy (Subtype.ext h)⟩
      · rintro ⟨hx,hxp⟩
        exact ⟨⟨x,hx⟩,fun h => hxp (congrArg Subtype.val h),rfl⟩
    rwa [heq] at hi
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' 2 (e p)
  let j := e.toOpenPartialHomeomorph.trans s
  have hsource : j.source = {p}ᶜ := by
    ext x
    simp [j,s,e.injective.eq_iff]
  have htarget : j.target = univ := by
    simp [j,s]
  let U : Set P := {p}ᶜ
  let eu : U ≃ₜ Schoenflies.Plane :=
    ((Homeomorph.setCongr hsource.symm).trans j.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr htarget).trans (Homeomorph.Set.univ _))
  have hCU : C ⊆ U := by
    intro x hx hxp
    exact hp (hxp ▸ hx)
  let C' : Set U := (Subtype.val : U → P) ⁻¹' C
  have hC' : TauCeti.IsJordanCurve C' :=
    isJordanCurve_preimage_subtype_of_subset U C hC hCU
  have heq : (Subtype.val : U → P) '' C'ᶜ = Cᶜ \ {p} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hxC,hxp⟩
      exact ⟨⟨x,hxp⟩,hxC,rfl⟩
  have hpU : IsPreconnected C'ᶜ :=
    IsInducing.subtypeVal.isPreconnected_image.mp (heq.symm ▸ hpre)
  exact SurfaceGenusZero.of_open_planar_embedding eu eu.isOpenEmbedding C' hC' hpU

/-- The checked simplex-boundary model identifies any PL two-sphere
with the usual round sphere, in exactly real dimension three. -/
def unitTwoSphereHomeomorph_of_isPLSphere
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsPLSphere 2 S) :
    S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let f := Classical.choose hS
  have hf := Classical.choose_spec hS
  let β : stdSimplexBoundary 3 ≃ₜ DifferentialGeometry.Simplex.boundary (Fin 4) :=
    { toFun := fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
      invFun := fun z => ⟨z.1.1,z.1.2,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk fun z => z.2.1).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let d : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact hf.homeomorph.symm.trans
    (β.trans (DifferentialGeometry.Simplex.stdSimplexNormedBoundarySphereHomeomorph d))

/-- A surface identified with a PL two-sphere satisfies the actual
Richards separating-circle definition used in Section 5. -/
theorem surfaceGenusZero_of_homeomorph_isPLSphere_two
    (P : Type) [TopologicalSpace P] [T2Space P] [ChartedSpace ℂ P]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hS : IsPLSphere 2 S) (e : S ≃ₜ P) :
    SurfaceGenusZero P :=
  surfaceGenusZero_of_homeomorph_unitTwoSphere P
    (e.symm.trans (unitTwoSphereHomeomorph_of_isPLSphere hS))

end MCWDClassification
#print axioms MCWDClassification.surfaceGenusZero_of_homeomorph_unitTwoSphere
#print axioms MCWDClassification.unitTwoSphereHomeomorph_of_isPLSphere
#print axioms MCWDClassification.surfaceGenusZero_of_homeomorph_isPLSphere_two
