module
public import MCWDClassification.DiscMatrixCommutatorChains
public import MCWDClassification.FuchsianCommutatorBackstep

@[expose] public section
open Set Topology
open scoped MatrixGroups Matrix.Norms.Operator
noncomputable section
namespace MCWDClassification

/-- The disc action of a determinant-one lift over a subgroup. -/
def discLiftsOverProjection (H : Subgroup DiscAut) : discSpecialLiftsOver H →* H where
  toFun p := ⟨discSpecialMatrixLiftProjection p.val, p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Small determinant-one representatives in a torsion-free Fuchsian group
have commuting disc actions. The proof uses the matrix contraction and the
already checked backwards commutator argument. -/
theorem fuchsian_commute_of_small_matrix_lifts
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (p q : discSpecialLiftsOver H.toSubgroup)
    (hp : ‖(discMatrixLiftRepresentation p.val.val : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16)
    (hq : ‖(discMatrixLiftRepresentation q.val.val : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 1 / 16) :
    Commute (discSpecialMatrixLiftProjection p.val) (discSpecialMatrixLiftProjection q.val) := by
  let : DiscreteTopology H := hH.1
  let R : discSpecialLiftsOver H.toSubgroup →* GL (Fin 2) ℂ :=
    discMatrixLiftRepresentation.comp
      (discSpecialMatrixLiftGroup.subtype.comp (discSpecialLiftsOver H.toSubgroup).subtype)
  let P := discLiftsOverProjection H.toSubgroup
  let c : ℕ → discSpecialLiftsOver H.toSubgroup :=
    fun n => Nat.rec q (fun _ r => p * r * p⁻¹ * r⁻¹) n
  have hstep (n : ℕ) : c (n + 1) = p * c n * p⁻¹ * (c n)⁻¹ := rfl
  have ht := discSpecialLift_commutator_chain_eventually_one H.toSubgroup
    (fun _ => R p) (fun n => R (c n))
    (fun n => ⟨c n, rfl⟩) (fun _ => hp) hq
    (fun n => by simp only [hstep, map_mul, map_inv])
  obtain ⟨N, hN⟩ := ht.exists
  have hcN : c N = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply discMatrixLiftRepresentation_injective
    exact hN
  have hdN : P (c N) = 1 := by rw [hcN, map_one]
  have hdstep (n : ℕ) : P (c (n + 1)) = P p * P (c n) * (P p)⁻¹ * (P (c n))⁻¹ := by
    simp only [hstep, map_mul, map_inv]
  exact fuchsian_commute_of_commutator_chain_terminates H hH
    (P p) (fun n => P (c n)) hdstep N hdN

end MCWDClassification
