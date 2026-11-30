module
public import MCWDClassification.DiscMatrixLiftKernel
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
open Set AreaDeficit.Surfaces
open scoped MatrixGroups
noncomputable section
namespace MCWDClassification

/-- A matrix representing a disc automorphism has no pole in the disc. -/
theorem discMatrixLift_denom_ne_zero (p : discMatrixLiftGroup) (z : unitDisc) :
    discMatrixLiftRepresentation p 1 0 * (z : ℂ) + discMatrixLiftRepresentation p 1 1 ≠ 0 := by
  intro hz
  have h := discMatrixLift_action p z
  rw [OnePoint.smul_some_eq_ite, ite_eq_left hz] at h
  exact OnePoint.infty_ne_coe _ h

/-- The fractional formula for an arbitrary compatible matrix lift. -/
theorem discMatrixLift_fractional_formula (p : discMatrixLiftGroup) (z : unitDisc) :
    ((discMatrixLiftProjection p).val z : ℂ) =
      (discMatrixLiftRepresentation p 0 0 * (z : ℂ) + discMatrixLiftRepresentation p 0 1) /
      (discMatrixLiftRepresentation p 1 0 * (z : ℂ) + discMatrixLiftRepresentation p 1 1) := by
  have h := discMatrixLift_action p z
  rw [OnePoint.smul_some_eq_ite, ite_eq_right (discMatrixLift_denom_ne_zero p z)] at h
  exact (OnePoint.coe_injective h).symm

/-- Continuity of matrices implies joint continuity of the represented
disc maps; the denominator cannot vanish anywhere in the disc. -/
theorem continuous_discMatrixLift_apply {T : Type*} [TopologicalSpace T]
    (p : T → discMatrixLiftGroup)
    (hp : Continuous (fun t => discMatrixLiftRepresentation (p t))) :
    Continuous (fun q : T × unitDisc => (discMatrixLiftProjection (p q.1)).val q.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun q : T × unitDisc => ((discMatrixLiftProjection (p q.1)).val q.2 : ℂ))
  simp_rw [discMatrixLift_fractional_formula]
  have hc : Continuous (fun q : T × unitDisc =>
      (discMatrixLiftRepresentation (p q.1) : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Units.continuous_val.comp (hp.comp continuous_fst)
  have hentry (i j : Fin 2) := (continuous_apply j).comp ((continuous_apply i).comp hc)
  apply Continuous.div
  · exact ((hentry 0 0).mul (continuous_subtype_val.comp continuous_snd)).add
      (hentry 0 1)
  · exact ((hentry 1 0).mul (continuous_subtype_val.comp continuous_snd)).add
      (hentry 1 1)
  · intro q
    exact discMatrixLift_denom_ne_zero (p q.1) q.2

/-- Both forward and inverse disc maps vary continuously with their
invertible matrix lifts, giving continuity in the checked DiscAut topology. -/
theorem continuous_discMatrixLift_projection_of_matrix {T : Type*} [TopologicalSpace T]
    (p : T → discMatrixLiftGroup)
    (hp : Continuous (fun t => discMatrixLiftRepresentation (p t))) :
    Continuous (fun t => discMatrixLiftProjection (p t)) := by
  apply discAutMaps_isInducing.continuous_iff.mpr
  apply Continuous.prodMk
  · exact ContinuousMap.continuous_of_continuous_uncurry
      (fun t => discAutForward (discMatrixLiftProjection (p t)))
      (continuous_discMatrixLift_apply p hp)
  · have hi : Continuous (fun t => discMatrixLiftRepresentation ((p t)⁻¹)) := by
      simpa only [map_inv, Function.comp_def] using (continuous_inv.comp hp)
    exact ContinuousMap.continuous_of_continuous_uncurry
      (fun t => discAutInverse (discMatrixLiftProjection (p t)))
      (continuous_discMatrixLift_apply (fun t => (p t)⁻¹) hi)

end MCWDClassification


