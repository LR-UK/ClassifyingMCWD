module
public import MCWDClassification.BlaschkeModelTerminalHoleStep
public import MCWDClassification.BlaschkeModelBackwardRow

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- One complete finite induction step of Proposition 7.1. Construct the
new critical terminal rows and then pull them back through every earlier
map, retaining all source invariants in one chosen row family. -/
theorem exists_model_hole_stage_extension
    (a : ℕ → ℝ) (F : ℕ → FiniteDiscHoleFamily) (m : ℕ)
    (ha : ∀ k < m, 0 < a k ∧ a k < 1)
    (hpre : ∀ k < m, (F k).support = ball (0 : ℂ) 1 ∩
      (modelBlaschkeEval (a k)) ⁻¹' (F (k + 1)).support)
    (hc : ∀ k < m, (modelBlaschkeCritical (a k) : ℂ) ∈ (F k).support)
    {α r : ℝ} (hα : 0 < α) (hα1 : α < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hi : InjOn (modelBlaschkeEval α) (closedBall (0 : ℂ) r))
    (hcr : r < ‖(modelBlaschkeCritical α : ℂ)‖)
    (hFR : (F m).support ⊆ closedBall (0 : ℂ) r) (hF0 : (0 : ℂ) ∉ (F m).support) :
    let b := Function.update a m α
    ∃ P : ℕ → FiniteDiscHoleFamily,
      (∀ k ≤ m, (F k).holes ⊆ (P k).holes) ∧
      (∀ k ≤ m, (P k).support = ball (0 : ℂ) 1 ∩
        (modelBlaschkeEval (b k)) ⁻¹' (P (k + 1)).support) ∧
      (∀ k ≤ m, Disjoint ((P k).support \ (F k).support) (ball (0 : ℂ) r)) ∧
      (∀ k ≤ m, (modelBlaschkeCritical (b k) : ℂ) ∈ (P k).support) ∧
      (∀ k ≤ m + 1, (0 : ℂ) ∉ (P k).support) ∧
      ∃ ε : ℝ, 0 < ε ∧ (P (m + 1)).support =
        closedBall (modelBlaschkeEval α (modelBlaschkeCritical α : ℂ)) ε ∪
          modelBlaschkeEval α '' (F m).support := by
  classical
  dsimp only
  obtain ⟨S, T, hFS, hST, hSout, hSc, hS0, hT0, ε, hε, hTform⟩ :=
    exists_model_terminal_hole_step hα hα1 hr0 hr1 hi hcr (F m) hFR hF0
  obtain ⟨Q, hQm, hFQ, hQpre, hQout, hQc, hQ0⟩ :=
    exists_model_backward_row_extension a F r m ha hpre hc S hFS hSout hS0
  let P := Function.update Q (m + 1) T
  have hPlow : ∀ k ≤ m, P k = Q k := by
    intro k hk
    exact Function.update_of_ne (by omega : k ≠ m + 1) T Q
  have hPtop : P (m + 1) = T := Function.update_self _ _ _
  have hparam : ∀ k < m, Function.update a m α k = a k := by
    intro k hk
    exact Function.update_of_ne (by omega : k ≠ m) α a
  have hparamtop : Function.update a m α m = α := Function.update_self _ _ _
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ε, hε, ?_⟩
  · intro k hk
    rw [hPlow k hk]
    exact hFQ k hk
  · intro k hk
    by_cases hkm : k = m
    · subst k
      rw [hparamtop, hPlow m le_rfl, hQm, hPtop]
      exact hST
    · have hlt : k < m := by omega
      rw [hparam k hlt, hPlow k hk, hPlow (k + 1) (by omega)]
      exact hQpre k hlt
  · intro k hk
    rw [hPlow k hk]
    exact hQout k hk
  · intro k hk
    by_cases hkm : k = m
    · subst k
      rw [hparamtop, hPlow m le_rfl, hQm]
      exact hSc
    · have hlt : k < m := by omega
      rw [hparam k hlt, hPlow k hk]
      exact hQc k hlt
  · intro k hk
    by_cases hkt : k = m + 1
    · subst k
      rw [hPtop]
      exact hT0
    · rw [hPlow k (by omega)]
      exact hQ0 k (by omega)
  · rw [hPtop]
    exact hTform

end MCWDClassification
