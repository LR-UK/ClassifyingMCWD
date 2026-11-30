module
public import MCWDClassification.SurfaceSimplexAttachmentEuler
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Homology
open DifferentialGeometry.Simplex
open DifferentialGeometry.Simplex.Attachment
open DifferentialGeometry.Topology.PiecewiseLinear
noncomputable section
namespace MCWDClassification

/-- Identify the nested simplex-boundary subtype used for attachment
with the ambient-coordinate boundary used by the PL library. -/
def simplexBoundarySubtypeHomeomorph (n : ℕ) :
    boundary (Fin (n + 2)) ≃ₜ stdSimplexBoundary (n + 1) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The actual full boundary of a finite simplex has finite homology,
by the existing geometric boundary-complex realization. -/
theorem finiteHomologyType_simplex_boundary (k : Type) [Field k] (n : ℕ) :
    finiteHomologyType k (TopCat.of (boundary (Fin (n + 2)))) := by
  obtain ⟨f, hf⟩ := isPLSphere_simplexBoundary_std n
  let K := simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)
  let : Finite K.faces :=
    (simplexBoundary_faces_finite (stdVertices n) (stdVertices_affineIndependent n)).to_subtype
  have hK := DifferentialGeometry.Topology.SimplicialComplex.finiteHomologyType_geometricSpace K k
  have hstd : finiteHomologyType k (TopCat.of (stdSimplexBoundary (n + 1))) :=
    (finiteHomologyType_iff_of_homeomorph k hf.homeomorph).mpr hK
  exact (finiteHomologyType_iff_of_homeomorph k (simplexBoundarySubtypeHomeomorph n)).mpr hstd

/-- Attaching an actual closed triangular disk along its entire boundary
adds one to Euler characteristic. No genus or capping identity is assumed. -/
theorem triangular_disk_attachment_euler
    {X P : TopCat}
    {g : TopCat.of (boundary (Fin 3)) ⟶ X}
    {r : TopCat.of (coordinateSet ℝ (Fin 3)) ⟶ P} {b : X ⟶ P}
    (h : IsPushout boundaryι g r b) (hX : finiteHomologyType ℚ X) :
    finiteHomologyType ℚ P ∧ eulerChar ℚ P = eulerChar ℚ X + 1 := by
  let : ContractibleSpace (coordinateSet ℝ (Fin 3)) :=
    (convex_coordinateSet ℝ (Fin 3)).contractibleSpace
      ⟨_, single_mem_coordinateSet ℝ (0 : Fin 3)⟩
  have hS : finiteHomologyType ℚ (TopCat.of (coordinateSet ℝ (Fin 3))) :=
    finiteHomologyType_of_contractible ℚ
  have hB := finiteHomologyType_simplex_boundary ℚ 1
  refine ⟨finiteHomologyType_of_simplex_attachment ℚ h hX hS hB, ?_⟩
  have hχB : eulerChar ℚ (TopCat.of (boundary (Fin 3))) = 0 := by
    exact (eulerChar_eq_of_homeomorph ℚ (X := TopCat.of (boundary (Fin 3)))
      (Y := TopCat.of (stdSimplexBoundary 2)) (simplexBoundarySubtypeHomeomorph 1)).trans
      ((eulerChar_stdSimplexBoundary 1).trans (by norm_num))
  have hχS : eulerChar ℚ (TopCat.of (coordinateSet ℝ (Fin 3))) = 1 :=
    eulerChar_of_contractible ℚ
  exact (eulerChar_simplex_attachment ℚ h hX hS hB).trans
    ((congrArg₂ (fun a c : ℤ => eulerChar ℚ X + a - c) hχS hχB).trans (sub_zero _))


/-- Iterating actual disk attachments adds the number of caps, retaining
finite homology at every stage. Boundary recognition and existence of the
capping pushouts are separate from this homological calculation. -/
theorem finite_triangular_disk_attachments_euler
    (X : ℕ → TopCat) (n : ℕ)
    (hX : finiteHomologyType ℚ (X 0))
    (hstep : ∀ i < n,
      ∃ (g : TopCat.of (boundary (Fin 3)) ⟶ X i)
        (r : TopCat.of (coordinateSet ℝ (Fin 3)) ⟶ X (i + 1))
        (b : X i ⟶ X (i + 1)), IsPushout boundaryι g r b) :
    finiteHomologyType ℚ (X n) ∧ eulerChar ℚ (X n) = eulerChar ℚ (X 0) + (n : ℤ) := by
  induction n with
  | zero => exact ⟨hX, by simp⟩
  | succ n ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨g, r, b, hh⟩ := hstep n (Nat.lt_succ_self n)
    obtain ⟨hfin, hχ⟩ := triangular_disk_attachment_euler hh hprev.1
    refine ⟨hfin, ?_⟩
    have hc := hχ.trans (congrArg (fun a : ℤ => a + 1) hprev.2)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hc

#print axioms simplexBoundarySubtypeHomeomorph
#print axioms finiteHomologyType_simplex_boundary
#print axioms triangular_disk_attachment_euler
#print axioms finite_triangular_disk_attachments_euler
end MCWDClassification
