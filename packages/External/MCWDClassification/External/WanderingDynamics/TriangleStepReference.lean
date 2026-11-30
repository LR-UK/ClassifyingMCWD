module
public import MCWDClassification.External.WanderingDynamics.TriangleState
public import FunctionTheory.Conformal.SmoothFiniteChain

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FiniteTriangle

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

/-- At the newly added row the reference is the original model map. -/
noncomputable def referenceMap (T : FiniteTriangle Φ k) (n : ℕ) : ℂ → ℂ :=
  if hn : n < k then T.currentEval ⟨n, hn⟩ else Φ.eval n

/-- The old row domains and the newly supplied terminal row domain. -/
def extendedDomain (T : FiniteTriangle Φ k) (U : ModelNeighborhood Φ k)
    (n : ℕ) : Set ℂ :=
  if hn : n < k then (T.neighborhood ⟨n, hn⟩).carrier else U.carrier

theorem referenceMap_marked (T : FiniteTriangle Φ k) (n : ℕ)
    {c : ℂ} (hc : c ∈ Φ.marks n) : T.referenceMap n c = Φ.eval n c := by
  classical
  by_cases hn : n < k
  · simpa only [referenceMap, dite_eq_left hn] using T.currentEval_marked ⟨n, hn⟩ hc
  · simp only [referenceMap, dite_eq_right hn]

theorem referenceMap_marked_degree (T : FiniteTriangle Φ k) (n : ℕ)
    {c : ℂ} (hc : c ∈ Φ.marks n) :
    analyticOrderAt (fun z => T.referenceMap n z - T.referenceMap n c) c =
      analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c := by
  classical
  by_cases hn : n < k
  · simpa only [referenceMap, dite_eq_left hn] using
      T.currentEval_marked_degree ⟨n, hn⟩ hc
  · simp only [referenceMap, dite_eq_right hn]

end FiniteTriangle

namespace TriangleState

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

/-- Natural-number indexing for the finite-chain correction theorem. -/
noncomputable def coordinateAt (S : TriangleState T) (n : ℕ) : ℂ ≃ₜ ℂ :=
  if hn : n ≤ k then S.coordinate ⟨n, Nat.lt_succ_of_le hn⟩ else Homeomorph.refl ℂ

theorem coordinateAt_eq (S : TriangleState T) (n : Fin (k + 1)) :
    S.coordinateAt n = S.coordinate n := by
  simp only [coordinateAt, dite_eq_left (Nat.le_of_lt_succ n.isLt)]

theorem coordinateAt_castSucc (S : TriangleState T) (n : Fin k) :
    S.coordinateAt (n : ℕ) = S.coordinate n.castSucc := by
  simpa only [Fin.val_castSucc] using S.coordinateAt_eq n.castSucc

theorem coordinateAt_succ (S : TriangleState T) (n : Fin k) :
    S.coordinateAt ((n : ℕ) + 1) = S.coordinate n.succ := by
  simpa only [Fin.val_succ] using S.coordinateAt_eq n.succ

theorem coordinateAt_terminal (S : TriangleState T) :
    S.coordinateAt k = Homeomorph.refl ℂ := by
  simpa only [coordinateAt, dite_eq_left le_rfl, Fin.last] using S.terminal

/-- The current finite conjugacy state supplies all the hypotheses of the
smooth finite-chain lemma. The tolerance depends only on this state, the old
triangle, the new row domain, and the requested orders and errors. -/
theorem exists_step_corrections (S : TriangleState T) (U : ModelNeighborhood Φ k)
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ n ≤ k, 0 < ε n) :
    ∃ δ > 0, ∀ f : ℕ → ℂ → ℂ,
      (∀ n ≤ k, AnalyticOnNhd ℂ (f n) (T.extendedDomain U n)) →
      (∀ n ≤ k, ∀ c ∈ Φ.marks n, f n c = T.referenceMap n c) →
      (∀ n ≤ k, ∀ c ∈ Φ.marks n,
        analyticOrderAt (fun z => T.referenceMap n z - T.referenceMap n c) c ≤
          analyticOrderAt (fun z => f n z - f n c) c) →
      (∀ n ≤ k, ∀ z ∈ T.extendedDomain U n, ‖T.referenceMap n z - f n z‖ ≤ δ) →
      ∃ E : ℕ → ℂ ≃ₜ ℂ,
        (∀ n ≤ k,
          ContDiff ℝ ∞ (E n : ℂ → ℂ) ∧ ContDiff ℝ ∞ ((E n).symm : ℂ → ℂ) ∧
          AnalyticOnNhd ℂ (E n : ℂ → ℂ) (S.coordinateAt n '' Φ.compactSet n) ∧
          (∀ a ∈ S.coordinateAt n '' Φ.compactSet n, deriv (E n : ℂ → ℂ) a ≠ 0) ∧
          (∀ c ∈ Φ.marks n, E n c = c) ∧
          (∀ z ∉ T.extendedDomain U n, E n z = z) ∧
          HasCompactSupport (fun z => E n z - z) ∧
          tsupport (fun z => E n z - z) ⊆ T.extendedDomain U n ∧
          FunctionTheory.finiteSmoothNormOn (m n)
            (fun z => E n (S.coordinateAt n z) - S.coordinateAt n z) univ <
              ENNReal.ofReal (ε n)) ∧
        (∀ n < k, ∀ a ∈ S.coordinateAt n '' Φ.compactSet n,
          (fun z => f n (E n z)) =ᶠ[𝓝 a]
            (fun z => E (n + 1) (T.referenceMap n z))) ∧
        ∀ a ∈ S.coordinateAt k '' Φ.compactSet k,
          (fun z => f k (E k z)) =ᶠ[𝓝 a] T.referenceMap k := by
  classical
  apply FunctionTheory.exists_smooth_finite_conformal_chain k
    Φ.compactSet (T.extendedDomain U) Φ.marks T.referenceMap S.coordinateAt m ε
  · exact fun n _ => Φ.isCompact n
  · intro n hn
    by_cases hnk : n < k
    · simpa only [FiniteTriangle.extendedDomain, dite_eq_left hnk] using
        (T.neighborhood ⟨n, hnk⟩).isOpen
    · simpa only [FiniteTriangle.extendedDomain, dite_eq_right hnk] using U.isOpen
  · intro n hn
    by_cases hnk : n < k
    · simpa only [FiniteTriangle.extendedDomain, dite_eq_left hnk,
        S.coordinateAt_castSucc ⟨n, hnk⟩] using S.current_image_subset_domain ⟨n, hnk⟩
    · have hnk' : n = k := by omega
      subst n
      simpa only [FiniteTriangle.extendedDomain, dite_eq_right (Nat.lt_irrefl k),
        S.coordinateAt_terminal, Homeomorph.coe_refl, Homeomorph.refl_apply, image_id] using U.contains_compact
  · exact fun n _ => Φ.finite_marks n
  · intro n hn c hc
    refine ⟨c, Φ.marks_subset_compact n hc, ?_⟩
    simpa only [coordinateAt, dite_eq_left hn] using
      S.fixes_marks ⟨n, Nat.lt_succ_of_le hn⟩ c hc
  · intro n hn
    by_cases hnk : n < k
    · simpa only [FiniteTriangle.extendedDomain, FiniteTriangle.referenceMap,
        dite_eq_left hnk] using T.analytic_currentEval ⟨n, hnk⟩
    · have hnk' : n = k := by omega
      subst n
      simpa only [FiniteTriangle.extendedDomain, FiniteTriangle.referenceMap,
        dite_eq_right (Nat.lt_irrefl k)] using
          (Φ.analytic_eval k).mono U.subset_domain
  · intro n hn
    by_cases hnk : n < k
    · simpa only [FiniteTriangle.referenceMap, dite_eq_left hnk,
        S.coordinateAt_castSucc ⟨n, hnk⟩] using S.locally_nonconstant_current ⟨n, hnk⟩
    · have hnk' : n = k := by omega
      subst n
      simpa only [FiniteTriangle.referenceMap, dite_eq_right (Nat.lt_irrefl k),
        S.coordinateAt_terminal, Homeomorph.coe_refl, Homeomorph.refl_apply, image_id] using
        (fun a ha => Φ.locally_nonconstant_eval k a (Φ.compact_subset_domain k ha))
  · intro n hn
    by_cases hnk : n < k
    · simpa only [FiniteTriangle.referenceMap, dite_eq_left hnk,
        S.coordinateAt_castSucc ⟨n, hnk⟩] using S.critical_control_current ⟨n, hnk⟩
    · have hnk' : n = k := by omega
      subst n
      simpa only [FiniteTriangle.referenceMap, dite_eq_right (Nat.lt_irrefl k),
        S.coordinateAt_terminal, Homeomorph.coe_refl, Homeomorph.refl_apply, image_id,
        MarkedHolomorphicSystem.eval] using Φ.critical_marked k
  · intro n hn
    have hn' : n ≤ k := hn.le
    have hnext : n + 1 ≤ k := hn
    simpa only [FiniteTriangle.referenceMap, dite_eq_left hn,
      S.coordinateAt_castSucc ⟨n, hn⟩, S.coordinateAt_succ ⟨n, hn⟩] using S.mapsTo_current_images ⟨n, hn⟩
  · intro n hn c hc
    rw [T.referenceMap_marked n hc]
    exact Φ.mapsTo_eval_marks n hc
  · intro n hn
    simpa only [coordinateAt, dite_eq_left hn] using
      (S.smooth ⟨n, Nat.lt_succ_of_le hn⟩).of_le (by simp)
  · exact hε

end TriangleState
end WanderingDynamics
