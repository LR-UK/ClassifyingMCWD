module
public import MCWDClassification.SmallDiscAutomorphisms
public import MCWDClassification.FuchsianCommutingNeighborhood

/-! The displacement form of the already checked direct Mobius
commuting-neighbourhood theorem. This is the classical thin-collar input;
no collar or embedded quotient is assumed. -/
@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Uniformly small displacement at zero puts EVERY fixed-point-free disc
automorphism into any prescribed identity neighbourhood. The existing
compactness/Hurwitz theorem discharges the uniformity. -/
theorem prop52_exists_free_zero_displacement_neighborhood
    (V : Set DiscAut) (hV : V ∈ 𝓝 (1 : DiscAut)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : DiscAut, (∀ a : unitDisc, e.val a ≠ a) →
      ‖(e.val discZero : ℂ)‖ < ε → e ∈ V := by
  classical
  by_contra hnot
  push Not at hnot
  choose e hfree hsmall hout using fun n : ℕ =>
    hnot (1/((n : ℝ)+1)) (by positivity)
  have hnorm : Tendsto (fun n => ‖((e n).val discZero : ℂ)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun n => (hsmall n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n => ((e n).val discZero : ℂ)) atTop (𝓝 (0 : ℂ))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  obtain ⟨n,hn⟩ := ((discAut_tendsto_one_of_fixedPointFree_and_zero e hfree hzero).eventually hV).exists
  exact hout n hn

/-- One displacement threshold works for all torsion-free Fuchsian groups.
This uses the already checked direct small-matrix commutation proof. -/
theorem prop52_exists_fuchsian_zero_displacement_commutation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : ClosedSubgroup DiscAut), IsTorsionFreeFuchsian H →
      ∀ e ∈ H, ∀ f ∈ H,
        (∀ a : unitDisc, e.val a ≠ a) → (∀ a : unitDisc, f.val a ≠ a) →
        ‖(e.val discZero : ℂ)‖ < ε → ‖(f.val discZero : ℂ)‖ < ε → Commute e f := by
  obtain ⟨V,hV,hcomm⟩ := exists_fuchsian_commuting_neighborhood
  obtain ⟨ε,hε,heps⟩ := prop52_exists_free_zero_displacement_neighborhood V hV
  exact ⟨ε,hε,fun H hH e he f hf hfree hff he0 hf0 =>
    hcomm H hH e he f hf (heps e hfree he0) (heps f hff hf0)⟩
end MCWDClassification

