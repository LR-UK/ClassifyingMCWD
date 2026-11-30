module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Four original boundary-homology algebra/coordinate lemmas, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; no surface-classification assumptions are imported here. -/
public import MCWDClassification.SurfaceOrderedChainCoordinatesPort
public import MCWDClassification.SurfaceCofaceCountingPort
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Algebra.EulerCharacteristic
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {k ι : Type u} [Field k]
def faceSubtypeEquivFacesOfCard (K : PreAbstractSimplicialComplex ι) [Finite K.faces] (m : ℕ) :
    {s : Finset ι // s ∈ K ∧ s.card = m} ≃ {s : Finset ι // s ∈ facesOfCard K m} where
  toFun s := ⟨s.1, (mem_facesOfCard K).mpr s.2⟩
  invFun s := ⟨s.1, (mem_facesOfCard K).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DifferentialGeometry.Topology.SimplicialComplex
namespace DifferentialGeometry.ShortComplex
universe v
variable {k : Type} [Field k]
theorem finrank_ker_eq_homology_add_range
    (S : CategoryTheory.ShortComplex (ModuleCat.{v} k)) [FiniteDimensional k S.X₂] :
    Module.finrank k (LinearMap.ker S.g.hom) = Module.finrank k S.homology +
      Module.finrank k (LinearMap.range S.f.hom) := by
  have h := finrank_eq_homology_add_range S
  have hr := S.g.hom.finrank_range_add_finrank_ker
  omega

end DifferentialGeometry.ShortComplex
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k]
theorem orderedNormalizedBoundary_intCast_apply
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → ℤ)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = n + 1}) :
    let _ := r
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex n
        (fun s => (c s.1 : k)) t =
      (orientedBoundary r K (n + 1) c t.1 : k) := by
  dsimp
  let _ := r
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [SimplicialComplex.orderedNormalizedBoundary_apply, finsum_eq_sum_of_fintype,
    orientedBoundary]
  push_cast
  let e := SimplicialComplex.faceSubtypeEquivFacesOfCard
    K.toPreAbstractSimplicialComplex (n + 2)
  calc
    (∑ s : {s : Finset E // s ∈ K.faces ∧ s.card = n + 2},
        (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k)) =
      ∑ s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)},
        (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact e.sum_comp
        (fun s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)} =>
          (c s.1 : k) * (simplexBoundaryCoefficient r s.1 t.1 : k))
    _ = ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2),
        (c s : k) * (simplexBoundaryCoefficient r s t.1 : k) := by
      exact Finset.sum_coe_sort
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2))
        (fun s : Finset E => (c s : k) * (simplexBoundaryCoefficient r s t.1 : k))

theorem orderedNormalizedBoundary_apply_eq_sum_faceCofaces
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = n + 1}) :
    let _ := r
    SimplicialComplex.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex n
        (fun s => c s.1) t =
      ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
  dsimp
  let _ := r
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [SimplicialComplex.orderedNormalizedBoundary_apply, finsum_eq_sum_of_fintype]
  let e := SimplicialComplex.faceSubtypeEquivFacesOfCard
    K.toPreAbstractSimplicialComplex (n + 2)
  calc
    (∑ s : {s : Finset E // s ∈ K.faces ∧ s.card = n + 2},
        c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k)) =
      ∑ s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)},
        c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact e.sum_comp
        (fun s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)} =>
          c s.1 * (simplexBoundaryCoefficient r s.1 t.1 : k))
    _ = ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
      exact Finset.sum_coe_sort
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2))
        (fun s : Finset E => c s * (simplexBoundaryCoefficient r s t.1 : k))
    _ = ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (simplexBoundaryCoefficient r s t.1 : k) := by
      symm
      apply Finset.sum_subset
      · intro s hs
        exact (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mpr
          ⟨((mem_faceCofaces K).mp hs).1, ((mem_faceCofaces K).mp hs).2.1⟩
      · intro s hs hst
        suffices simplexBoundaryCoefficient r s t.1 = 0 by rw [this, Int.cast_zero, mul_zero]
        rw [simplexBoundaryCoefficient]
        apply Finset.sum_eq_zero
        intro v hv
        rw [ite_eq_right]
        intro herase
        apply hst
        apply (mem_faceCofaces K).mpr
        refine ⟨((SimplicialComplex.mem_facesOfCard
          K.toPreAbstractSimplicialComplex).mp hs).1,
          ((SimplicialComplex.mem_facesOfCard
            K.toPreAbstractSimplicialComplex).mp hs).2, ?_⟩
        rw [← herase]
        exact Finset.erase_subset v s

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.SimplicialComplex.faceSubtypeEquivFacesOfCard
#print axioms DifferentialGeometry.ShortComplex.finrank_ker_eq_homology_add_range
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedBoundary_intCast_apply
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.orderedNormalizedBoundary_apply_eq_sum_faceCofaces
