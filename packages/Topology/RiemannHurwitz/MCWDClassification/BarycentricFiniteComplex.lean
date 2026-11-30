module
public import MCWDClassification.SimplexCoordinateCompatibility
public import MCWDClassification.External.ClassificationOfSurfaces.Moise.GeometricTriangulation
public import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
public import Mathlib.LinearAlgebra.StdBasis

set_option backward.isDefEq.respectTransparency false
@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification
open LeanEval.Topology.ClassificationOfSurfaces

/-- The nonempty subfaces of a finite family of vertex sets. -/
def finiteFaceClosure {V : Type*} (F : Finset (Finset V)) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ F, s ⊆ t}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    obtain ⟨u, hu, hsu⟩ := hs.2
    exact ⟨ht, u, hu, hts.trans hsu⟩

/-- Realize the finite subface family by the standard basis in the actual
barycentric coordinate space used by the imported Moise–Radó theorem. -/
def barycentricFiniteComplex {V : Type*} [Fintype V] (F : Finset (Finset V)) :
    Geometry.SimplicialComplex ℝ (V → ℝ) := by
  classical
  apply Geometry.SimplicialComplex.ofAffineIndependent
    ((finiteFaceClosure F).map (fun v : V => Pi.single v (1 : ℝ)))
  have h : AffineIndependent ℝ (fun v : V => Pi.single v (1 : ℝ)) := by
    have heq : (fun v : V => Pi.single v (1 : ℝ)) = (Pi.basisFun ℝ V : V → V → ℝ) := by
      funext v
      exact (Pi.basisFun_apply ℝ V v).symm
    rw [heq]
    exact (Pi.basisFun ℝ V).linearIndependent.affineIndependent
  apply h.range.mono
  intro x hx
  obtain ⟨s, ⟨t, ht, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨v, rfl⟩

/-- A barycentric face is exactly the convex hull of its standard-basis vertices. -/
theorem geometricFace_eq_convexHull_basis {V : Type*} [Fintype V] [DecidableEq V] (t : Finset V) :
    GeometricFace V t = convexHull ℝ ((fun v : V => Pi.single v (1 : ℝ)) '' (t : Set V)) := by
  classical
  have hconv : Convex ℝ (GeometricFace V t) := by
    intro x hx y hy a b ha hb hab
    refine ⟨(Convexity.StdSimplex.convex_coordinateSet ℝ V) hx.1 hy.1 ha hb hab, ?_⟩
    intro v hv
    simp [hx.2 v hv, hy.2 v hv]
  refine subset_antisymm ?_ (convexHull_min ?_ hconv)
  · intro x hx
    have hsum : ∑ v ∈ t, x v = 1 := by
      rw [← hx.1.2]
      exact Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hx.2 v hv)
    have hrepr : (∑ v ∈ t, x v • Pi.single v (1 : ℝ)) = x := by
      ext v
      by_cases hv : v ∈ t
      · simp [Pi.single_apply, hv]
      · simp [Pi.single_apply, hv, hx.2 v hv]
    have hm : t.centerMass x (fun v : V => Pi.single v (1 : ℝ)) ∈
        convexHull ℝ ((fun v : V => Pi.single v (1 : ℝ)) '' (t : Set V)) :=
      t.centerMass_mem_convexHull (fun v _ => hx.1.1 v)
        (by rw [hsum]; norm_num) (fun v hv => ⟨v, hv, rfl⟩)
    rwa [t.centerMass_eq_of_sum_1 _ hsum, hrepr] at hm
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨Convexity.StdSimplex.single_mem_coordinateSet ℝ v, ?_⟩
    intro w hw
    have hwv : w ≠ v := fun h => hw (h ▸ hv)
    simp [hwv]

/-- The adapter is finite in its actual face set. -/
theorem barycentricFiniteComplex_finite_faces {V : Type*} [Fintype V]
    (F : Finset (Finset V)) : (barycentricFiniteComplex F).faces.Finite := by
  classical
  exact (Set.toFinite (finiteFaceClosure F).faces).image
    (fun s => s.image (fun v : V => Pi.single v (1 : ℝ)))

/-- The imported barycentric realization and Mathlib geometric complex have
exactly the same underlying subset, not merely compatible incidence counts. -/
theorem barycentricFiniteComplex_space {V : Type*} [Fintype V]
    (F : Finset (Finset V)) :
    (barycentricFiniteComplex F).space = GeometricRealization V F := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨t, ht, rfl⟩, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨hne, T, hTF, htT⟩ := ht
    have hxface : x ∈ GeometricFace V t := by
      rw [geometricFace_eq_convexHull_basis]
      simpa only [Finset.coe_image] using hx
    exact ⟨hxface.1, T, hTF, fun v hv => hxface.2 v (fun hvt => hv (htT hvt))⟩
  · rintro ⟨hxstd, t, htF, hxt⟩
    have hxface : x ∈ GeometricFace V t := ⟨hxstd, hxt⟩
    have htne : t.Nonempty := (GeometricFace.nonempty_iff (V := V) t).mp ⟨x, hxface⟩
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨t.image (fun v : V => Pi.single v (1 : ℝ)), ⟨t, ⟨htne, t, htF, Finset.Subset.refl t⟩, rfl⟩, ?_⟩
    simpa only [Finset.coe_image, ← geometricFace_eq_convexHull_basis] using hxface

/-- The adapter preserves the dimension bound from triangular maximal faces. -/
theorem barycentricFiniteComplex_face_card_le_three {V : Type*} [Fintype V]
    (F : Finset (Finset V)) (hF : ∀ t ∈ F, t.card = 3) :
    ∀ s ∈ (barycentricFiniteComplex F).faces, s.card ≤ 3 := by
  classical
  intro s hs
  obtain ⟨t, ⟨hne, T, hTF, htT⟩, rfl⟩ := hs
  exact (Finset.card_image_le.trans (Finset.card_le_card htT)).trans_eq (hF T hTF)

/-- A faithful imported triangulation supplies an actual finite Mathlib
geometric complex, with a homeomorphism onto the very same input space.
This adapter assumes the triangulation data; its surface-existence producer
is audited separately. -/
theorem exists_finite_mathlib_complex_of_geometricTriangulation
    {S : Type*} [TopologicalSpace S] (T : GeometricTriangulation S) :
    ∃ (V : Type) (_ : Fintype V) (K : Geometry.SimplicialComplex ℝ (V → ℝ)),
      K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ Nonempty (K.space ≃ₜ S) := by
  classical
  refine ⟨T.Vertex, T.vertexFintype, barycentricFiniteComplex T.faces,
    barycentricFiniteComplex_finite_faces T.faces,
    barycentricFiniteComplex_face_card_le_three T.faces T.faces_card, ?_⟩
  exact ⟨(Homeomorph.setCongr (barycentricFiniteComplex_space T.faces)).trans T.homeo⟩

end MCWDClassification
