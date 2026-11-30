module
public import MCWDClassification.SurfaceClosedPlanarTriangulation

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology Filter
namespace MCWDClassification

/-- Express an actual chart domain on a subspace as an ambient subset
with the same local carrier germ. These are exactly the inputs needed
by the existing finite geometric vertex-link theorem; no link sphere
or combinatorial-manifold conclusion is assumed here. -/
theorem exists_ambient_planar_chart_germ
    {E P : Type*} [TopologicalSpace E] [TopologicalSpace P] [ChartedSpace ℂ P]
    (A : Set E) (h : A ≃ₜ P) (v : A) :
    ∃ (M : Set E) (U : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U ∧ Nonempty (M ≃ₜ U) ∧
      ∀ᶠ y in 𝓝 v.val, y ∈ A ↔ y ∈ M := by
  let q := h.toOpenPartialHomeomorph.trans (chartAt ℂ (h v))
  have hvq : v ∈ q.source := ⟨mem_univ _,mem_chart_source ℂ (h v)⟩
  have hind : IsInducing (Subtype.val : A → E) := IsInducing.subtypeVal
  obtain ⟨O,hO,hOW⟩ := hind.isOpen_iff.mp q.open_source
  let M := (Subtype.val : A → E) '' q.source
  let U := EremenkosConjecture.complexPlaneHomeomorph '' q.target
  have hU : IsOpen U :=
    EremenkosConjecture.complexPlaneHomeomorph.isOpenMap q.target q.open_target
  let em : q.source ≃ₜ M := IsEmbedding.subtypeVal.homeomorphImage q.source
  let ec : M ≃ₜ U := em.symm.trans
    (q.toHomeomorphSourceTarget.trans (EremenkosConjecture.complexPlaneHomeomorph.image q.target))
  refine ⟨M,U,hU,⟨ec⟩,?_⟩
  have hvO : v.val ∈ O := (Set.ext_iff.mp hOW v).mpr hvq
  filter_upwards [hO.mem_nhds hvO] with y hyO
  constructor
  · intro hyA
    let z : A := ⟨y,hyA⟩
    exact ⟨z,(Set.ext_iff.mp hOW z).mp hyO,rfl⟩
  · rintro ⟨z,_hz,hzy⟩
    exact hzy ▸ z.property

end MCWDClassification
#print axioms MCWDClassification.exists_ambient_planar_chart_germ
