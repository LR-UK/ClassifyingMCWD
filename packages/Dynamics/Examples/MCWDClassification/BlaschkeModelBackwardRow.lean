module
public import MCWDClassification.BlaschkeModelPullbackExtension

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Iterate the checked backward extension through a whole finite source
row. One compatible row is constructed, with all old components, critical
points, zero avoidance and the uniform new-hole exclusion retained. -/
theorem exists_model_backward_row_extension
    (a : ℕ → ℝ) (F : ℕ → FiniteDiscHoleFamily) (r : ℝ) (m : ℕ) :
    (∀ k < m, 0 < a k ∧ a k < 1) →
    (∀ k < m, (F k).support = ball (0 : ℂ) 1 ∩
      (modelBlaschkeEval (a k)) ⁻¹' (F (k + 1)).support) →
    (∀ k < m, (modelBlaschkeCritical (a k) : ℂ) ∈ (F k).support) →
    ∀ U : FiniteDiscHoleFamily, (F m).holes ⊆ U.holes →
    Disjoint (U.support \ (F m).support) (ball (0 : ℂ) r) → (0 : ℂ) ∉ U.support →
    ∃ P : ℕ → FiniteDiscHoleFamily, P m = U ∧
      (∀ k ≤ m, (F k).holes ⊆ (P k).holes) ∧
      (∀ k < m, (P k).support = ball (0 : ℂ) 1 ∩
        (modelBlaschkeEval (a k)) ⁻¹' (P (k + 1)).support) ∧
      (∀ k ≤ m, Disjoint ((P k).support \ (F k).support) (ball (0 : ℂ) r)) ∧
      (∀ k < m, (modelBlaschkeCritical (a k) : ℂ) ∈ (P k).support) ∧
      ∀ k ≤ m, (0 : ℂ) ∉ (P k).support := by
  classical
  induction m with
  | zero =>
    intro ha hpre hc U hFU hout hU0
    refine ⟨fun _ => U, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by omega
      simpa only [hk0] using hFU
    · intro k hk
      omega
    · intro k hk
      have hk0 : k = 0 := by omega
      simpa only [hk0] using hout
    · intro k hk
      omega
    · intro k hk
      exact hU0
  | succ m ih =>
    intro ha hpre hc U hFU hout hU0
    obtain ⟨V, hFV, hVpre, hVout, hVc, hV0⟩ := exists_model_pullback_extension
      (ha m (by omega)).1 (ha m (by omega)).2
      (F m) (F (m + 1)) U (hpre m (by omega)) (hc m (by omega)) hFU hout hU0
    obtain ⟨P, hPm, hFP, hPpre, hPout, hPc, hP0⟩ := ih
      (fun k hk => ha k (by omega)) (fun k hk => hpre k (by omega))
      (fun k hk => hc k (by omega)) V hFV hVout hV0
    let Q := Function.update P (m + 1) U
    have hQlow : ∀ k ≤ m, Q k = P k := by
      intro k hk
      exact Function.update_of_ne (by omega : k ≠ m + 1) U P
    have hQtop : Q (m + 1) = U := Function.update_self _ _ _
    refine ⟨Q, hQtop, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkt : k = m + 1
      · subst k
        rw [hQtop]
        exact hFU
      · rw [hQlow k (by omega)]
        exact hFP k (by omega)
    · intro k hk
      by_cases hkm : k = m
      · subst k
        rw [hQlow m le_rfl, hPm, hQtop]
        exact hVpre
      · rw [hQlow k (by omega), hQlow (k + 1) (by omega)]
        exact hPpre k (by omega)
    · intro k hk
      by_cases hkt : k = m + 1
      · subst k
        rw [hQtop]
        exact hout
      · rw [hQlow k (by omega)]
        exact hPout k (by omega)
    · intro k hk
      by_cases hkm : k = m
      · subst k
        rw [hQlow m le_rfl, hPm]
        exact hVc
      · rw [hQlow k (by omega)]
        exact hPc k (by omega)
    · intro k hk
      by_cases hkt : k = m + 1
      · subst k
        rw [hQtop]
        exact hU0
      · rw [hQlow k (by omega)]
        exact hP0 k (by omega)

end MCWDClassification
