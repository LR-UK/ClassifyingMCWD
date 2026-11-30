module
public import MCWDClassification.External.WanderingDynamics.AdaptiveSelection

@[expose] public section

namespace WanderingDynamics.AdaptiveProblem

set_option autoImplicit false

/-- Admissible histories retain the actual recursively selected states.
This makes quantities chosen from finite states identifiable in later limits. -/
theorem exists_selected_states (P : WanderingDynamics.AdaptiveProblem)
    (step : ∀ k h s u, WanderingDynamics.AdaptiveStep P k h s u)
    (h : (k : ℕ) → P.History k)
    (htruncate : ∀ k, P.truncate k (h (k + 1)) = h k)
    (hclose : ∀ k, P.close k (h (k + 1))
      (P.tolerance step k (h k) (P.extra k (h (k + 1))))) :
    ∃ s : (k : ℕ) → P.State k (h k),
      (∀ k, P.selection step k (h k) = some (s k)) ∧
      s 0 = P.initial (h 0) ∧
      ∀ k, P.relates k (h k) (h (k + 1)) (s k) (s (k + 1)) := by
  classical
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
  refine ⟨s, hs, ?_, ?_⟩
  · have H : some (P.initial (h 0)) = some (s 0) := hs 0
    exact (Option.some.inj H).symm
  · intro k
    have H := P.selected_successor step k (h (k + 1))
    rw [htruncate k] at H
    obtain ⟨s', hs', hrel⟩ := H (s k) (hs k) (hclose k)
    have heq : s' = s (k + 1) := Option.some.inj (hs'.symm.trans (hs (k + 1)))
    simpa only [heq] using hrel

end WanderingDynamics.AdaptiveProblem
