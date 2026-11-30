module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

namespace WanderingDynamics

set_option autoImplicit false

/-- Finite histories, their states, and the data newly available at a step.
State types are allowed to be empty for inadmissible histories. -/
structure AdaptiveProblem where
  History : ℕ → Type
  Extra : ℕ → Type
  State : ∀ k, History k → Type
  truncate : ∀ k, History (k + 1) → History k
  extra : ∀ k, History (k + 1) → Extra k
  close : ∀ k, History (k + 1) → ℝ → Prop
  relates : ∀ k (h : History k) (h' : History (k + 1)), State k h → State (k + 1) h' → Prop
  initial : ∀ h : History 0, State 0 h

/-- A positive tolerance and a choice of next states for sufficiently close
extensions of one specified finite history and its current state. -/
structure AdaptiveStep (P : AdaptiveProblem) (k : ℕ)
    (h : P.History k) (s : P.State k h) (u : P.Extra k) where
  tolerance : ℝ
  positive : 0 < tolerance
  next : ∀ h' : P.History (k + 1), P.truncate k h' = h → P.extra k h' = u →
    P.close k h' tolerance → P.State (k + 1) h'
  related : ∀ (h' : P.History (k + 1)) (hp : P.truncate k h' = h)
    (hu : P.extra k h' = u) (hc : P.close k h' tolerance),
    P.relates k h h' s (next h' hp hu hc)

namespace AdaptiveProblem

variable (P : AdaptiveProblem)
variable (step : ∀ k h s u, AdaptiveStep P k h s u)

/-- Recursive state choices, with no state selected after an inadmissible step. -/
noncomputable def selection : (k : ℕ) → (h : P.History k) → Option (P.State k h)
  | 0, h => some (P.initial h)
  | k + 1, h' => by
      classical
      exact match selection k (P.truncate k h') with
      | none => none
      | some s =>
        let A := step k (P.truncate k h') s (P.extra k h')
        if hc : P.close k h' A.tolerance then some (A.next h' rfl rfl hc) else none

/-- The tolerance sees the finite history and the new auxiliary data.
For histories with no selected state a positive default is used. -/
noncomputable def tolerance (k : ℕ) (h : P.History k) (u : P.Extra k) : ℝ :=
  match P.selection step k h with
  | none => 1
  | some s => (step k h s u).tolerance

theorem tolerance_pos (k : ℕ) (h : P.History k) (u : P.Extra k) :
    0 < P.tolerance step k h u := by
  cases hs : P.selection step k h with
  | none =>
    simp only [tolerance, hs]
    exact zero_lt_one
  | some s =>
    simpa only [tolerance, hs] using (step k h s u).positive

theorem selected_successor (k : ℕ) (h' : P.History (k + 1))
    (s : P.State k (P.truncate k h'))
    (hs : P.selection step k (P.truncate k h') = some s)
    (hc : P.close k h' (P.tolerance step k (P.truncate k h') (P.extra k h'))) :
    ∃ s' : P.State (k + 1) h',
      P.selection step (k + 1) h' = some s' ∧
      P.relates k (P.truncate k h') h' s s' := by
  classical
  let A := step k (P.truncate k h') s (P.extra k h')
  have hA : P.close k h' A.tolerance := by
    simpa only [tolerance, hs, A] using hc
  refine ⟨A.next h' rfl rfl hA, ?_, A.related h' rfl rfl hA⟩
  simp only [selection, hs]
  exact dite_eq_left hA

include step in
/-- Local transition choices yield tolerances chosen before the infinite
history is supplied. Every coherent history satisfying them has a coherent
sequence of states, with the required relation between successive states.
This handles inadmissible finite histories without assuming they have states. -/
theorem exists_adaptive_tolerances :
    ∃ δ : (k : ℕ) → P.History k → P.Extra k → ℝ,
      (∀ k h u, 0 < δ k h u) ∧
      ∀ (h : (k : ℕ) → P.History k),
        (∀ k, P.truncate k (h (k + 1)) = h k) →
        (∀ k, P.close k (h (k + 1)) (δ k (h k) (P.extra k (h (k + 1))))) →
        ∃ s : (k : ℕ) → P.State k (h k),
          s 0 = P.initial (h 0) ∧
          ∀ k, P.relates k (h k) (h (k + 1)) (s k) (s (k + 1)) := by
  classical
  refine ⟨P.tolerance step, P.tolerance_pos step, ?_⟩
  intro h htruncate hclose
  have Hex : ∀ k, ∃ s : P.State k (h k), P.selection step k (h k) = some s := by
    intro k
    induction k with
    | zero => exact ⟨P.initial (h 0), rfl⟩
    | succ k ih =>
      obtain ⟨s, hs⟩ := ih
      have H := P.selected_successor step k (h (k + 1))
      rw [htruncate k] at H
      obtain ⟨s', hs', _⟩ := H s hs (hclose k)
      exact ⟨s', hs'⟩
  choose s hs using Hex
  refine ⟨s, ?_, ?_⟩
  · have H : some (P.initial (h 0)) = some (s 0) := hs 0
    exact (Option.some.inj H).symm
  · intro k
    have H := P.selected_successor step k (h (k + 1))
    rw [htruncate k] at H
    obtain ⟨s', hs', hrel⟩ := H (s k) (hs k) (hclose k)
    have heq : s' = s (k + 1) := Option.some.inj (hs'.symm.trans (hs (k + 1)))
    simpa only [heq] using hrel


/-- Adaptive tolerances may also be required to obey a predetermined positive
summable schedule, provided admissibility is monotone in the tolerance. -/
theorem exists_bounded_adaptive_tolerances
    (bound : ℕ → ℝ) (hbound : ∀ k, 0 < bound k)
    (hmono : ∀ k h' δ δ', δ ≤ δ' → P.close k h' δ → P.close k h' δ')
    (step : ∀ k h s u, AdaptiveStep P k h s u) :
    ∃ δ : (k : ℕ) → P.History k → P.Extra k → ℝ,
      (∀ k h u, 0 < δ k h u) ∧
      (∀ k h u, δ k h u ≤ bound k) ∧
      ∀ (h : (k : ℕ) → P.History k),
        (∀ k, P.truncate k (h (k + 1)) = h k) →
        (∀ k, P.close k (h (k + 1)) (δ k (h k) (P.extra k (h (k + 1))))) →
        ∃ s : (k : ℕ) → P.State k (h k),
          s 0 = P.initial (h 0) ∧
          ∀ k, P.relates k (h k) (h (k + 1)) (s k) (s (k + 1)) := by
  obtain ⟨δ, hδ, Hδ⟩ := P.exists_adaptive_tolerances step
  refine ⟨fun k h u => min (δ k h u) (bound k),
    (fun k h u => lt_min (hδ k h u) (hbound k)),
    (fun k h u => min_le_right _ _), ?_⟩
  intro h hh hc
  exact Hδ h hh (fun k => hmono k (h (k + 1)) _ _
    (min_le_left _ _) (hc k))

end AdaptiveProblem
end WanderingDynamics
