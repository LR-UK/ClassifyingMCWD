module
public import MCWDClassification.Prop52FullDiscCoordinateSequence

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Orient periods of the SAME actual coordinate family positively.
Only the selected deck generator is inverted; origin displacement is
preserved, hence so is any already proved minimizing property. -/
theorem prop52_orient_same_actual_coordinate_periods
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z) (N : ℕ)
    (γ : ∀ n, discDeckGroup (P.cover (n + N)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (f : ℕ → ℂ → ℂ) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hshift : ∀ᶠ n in atTop, t n ≠ 0 ∧ ∀ a : unitDisc,
      f n ((γ n).val.val a) = f n a + (t n : ℂ)) :
    ∃ δ : ∀ n, discDeckGroup (P.cover (n + N)),
      (∀ n, δ n = γ n ∨ δ n = (γ n)⁻¹) ∧ (∀ n, δ n ≠ 1) ∧
      Tendsto (fun n => (δ n).val) atTop (𝓝 1) ∧
      (∀ n, ‖((δ n).val.val discZero : ℂ)‖ = ‖((γ n).val.val discZero : ℂ)‖) ∧
      Tendsto (fun n => |t n|) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, 0 < |t n| ∧ ∀ a : unitDisc,
        f n ((δ n).val.val a) = f n a + ((|t n| : ℝ) : ℂ) := by
  classical
  let δ (n : ℕ) : discDeckGroup (P.cover (n + N)) :=
    if 0 ≤ t n then γ n else (γ n)⁻¹
  have hδlim : Tendsto (fun n => (δ n).val) atTop (𝓝 1) := by
    rw [tendsto_def]
    intro S hS
    have hi : Tendsto (fun n => ((γ n).val)⁻¹) atTop (𝓝 1) := by simpa using hγ.inv
    filter_upwards [hγ.eventually hS, hi.eventually hS] with n hn hin
    change (δ n).val ∈ S
    by_cases ht0 : 0 ≤ t n
    · rw [show δ n = γ n from ite_eq_left ht0]
      exact hn
    · rw [show δ n = (γ n)⁻¹ from ite_eq_right ht0]
      exact hin
  refine ⟨δ, ?_, ?_, hδlim, ?_, by simpa using ht.abs, ?_⟩
  · intro n
    by_cases ht0 : 0 ≤ t n
    · exact Or.inl (ite_eq_left ht0)
    · exact Or.inr (ite_eq_right ht0)
  · intro n
    by_cases ht0 : 0 ≤ t n
    · simpa only [δ, ite_eq_left ht0] using hne n
    · simpa only [δ, ite_eq_right ht0, inv_ne_one] using hne n
  · intro n
    by_cases ht0 : 0 ≤ t n
    · rw [show δ n = γ n from ite_eq_left ht0]
    · rw [show δ n = (γ n)⁻¹ from ite_eq_right ht0]
      exact prop52_norm_inverse_at_zero (γ n).val
  · filter_upwards [hshift] with n hn
    refine ⟨abs_pos.mpr hn.1, ?_⟩
    intro a
    by_cases ht0 : 0 ≤ t n
    · simpa only [δ, ite_eq_left ht0, abs_of_nonneg ht0] using hn.2 a
    · have h := hn.2 (((γ n)⁻¹).val.val a)
      have hinv : (γ n).val.val (((γ n)⁻¹).val.val a) = a := (γ n).val.val.apply_symm_apply a
      rw [hinv] at h
      have hsub := eq_sub_of_add_eq h.symm
      simpa only [δ, ite_eq_right ht0, abs_of_neg (lt_of_not_ge ht0),
        Complex.ofReal_neg, sub_eq_add_neg] using hsub

end MCWDClassification
