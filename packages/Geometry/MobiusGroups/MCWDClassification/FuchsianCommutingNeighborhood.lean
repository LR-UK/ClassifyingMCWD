module
public import MCWDClassification.DiscNormalizedMatrices
public import MCWDClassification.FuchsianSmallMatrixLifts

@[expose] public section
open Set Topology
open scoped MatrixGroups Matrix.Norms.Operator
noncomputable section
namespace MCWDClassification

def discNormalizedLift (e : DiscAut) : discMatrixLiftGroup :=
  discScalarLift (Units.mk0 (discMatrixNormalizer e) (discMatrixNormalizer_ne_zero e)) *
    ⟨(discAutGL e, e), discAutGL_smul_coe e⟩

theorem discNormalizedLift_projection (e : DiscAut) :
    discMatrixLiftProjection (discNormalizedLift e) = e := by
  change 1 * e = e
  exact one_mul e

theorem discNormalizedLift_matrix (e : DiscAut) :
    (discMatrixLiftRepresentation (discNormalizedLift e) : Matrix (Fin 2) (Fin 2) ℂ) =
      discNormalizedMatrix e := by
  change Matrix.scalar (Fin 2) (discMatrixNormalizer e) * discAutMatrix e = _
  ext i j
  simp [Matrix.scalar, Matrix.mul_apply, Matrix.diagonal, discNormalizedMatrix]

def discNormalizedSpecialLift (e : DiscAut) : discSpecialMatrixLiftGroup :=
  ⟨discNormalizedLift e, by
    change Matrix.GeneralLinearGroup.det (discMatrixLiftRepresentation (discNormalizedLift e)) = 1
    apply Units.ext
    change Matrix.det (discMatrixLiftRepresentation (discNormalizedLift e) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [discNormalizedLift_matrix, discNormalizedMatrix_det]⟩

theorem discNormalizedSpecialLift_projection (e : DiscAut) :
    discSpecialMatrixLiftProjection (discNormalizedSpecialLift e) = e :=
  discNormalizedLift_projection e

/-- A single identity neighbourhood works for every torsion-free Fuchsian subgroup.
This is the local commutation input for the direct Mobius argument. -/
theorem exists_fuchsian_commuting_neighborhood :
    ∃ V ∈ 𝓝 (1 : DiscAut), ∀ (H : ClosedSubgroup DiscAut), IsTorsionFreeFuchsian H →
      ∀ e ∈ H, ∀ f ∈ H, e ∈ V → f ∈ V → Commute e f := by
  let V : Set DiscAut := {e | ‖discNormalizedMatrix e - 1‖ < 1 / 16}
  have hV : V ∈ 𝓝 (1 : DiscAut) := by
    have hc := (continuousAt_discNormalizedMatrix_one.sub (continuousAt_const (y := (1 : Matrix (Fin 2) (Fin 2) ℂ)))).norm
    have h := hc.eventually (gt_mem_nhds (show
      ‖discNormalizedMatrix 1 - 1‖ < (1 / 16 : ℝ) by rw [discNormalizedMatrix_one]; norm_num))
    exact h
  refine ⟨V, hV, ?_⟩
  intro H hH e he f hf heV hfV
  let p : discSpecialLiftsOver H.toSubgroup := ⟨discNormalizedSpecialLift e, by
    change discSpecialMatrixLiftProjection (discNormalizedSpecialLift e) ∈ H
    rwa [discNormalizedSpecialLift_projection]⟩
  let q : discSpecialLiftsOver H.toSubgroup := ⟨discNormalizedSpecialLift f, by
    change discSpecialMatrixLiftProjection (discNormalizedSpecialLift f) ∈ H
    rwa [discNormalizedSpecialLift_projection]⟩
  have hp : ‖(discMatrixLiftRepresentation p.val.val : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16 := by
    change ‖(discMatrixLiftRepresentation (discNormalizedLift e) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16
    rw [discNormalizedLift_matrix]
    exact le_of_lt heV
  have hq : ‖(discMatrixLiftRepresentation q.val.val : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16 := by
    change ‖(discMatrixLiftRepresentation (discNormalizedLift f) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16
    rw [discNormalizedLift_matrix]
    exact le_of_lt hfV
  simpa only [p, q, discNormalizedSpecialLift_projection] using
    fuchsian_commute_of_small_matrix_lifts H hH p q hp hq

end MCWDClassification

