module
public import MCWDClassification.ConnectivitySequences

@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- A sequence eventually in{1,2} with no late2→1 transition stabilises.
This is the last numerical step in the source's covering argument. -/
theorem conditional15_small_connectivity_stabilises (c : ℕ → ℕ∞)
    (N : ℕ) (hsmall : ∀ n ≥ N, c n = 1 ∨ c n = 2)
    (hstep : ∀ n ≥ N, c n = 2 → c (n+1) ≠ 1) :
    (∃ M : ℕ, ∀ n ≥ M, c n = 1) ∨ (∃ M : ℕ, ∀ n ≥ M, c n = 2) := by
  by_cases htwo : ∃ n ≥ N, c n = 2
  · obtain ⟨M,hMN,hM⟩ := htwo
    right
    refine ⟨M,fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact hM
    | succ n hn ih =>
        exact (hsmall (n+1) (by omega)).resolve_left (hstep n (by omega) ih)
  · left
    refine ⟨N,fun n hn => ?_⟩
    exact (hsmall n hn).resolve_right (fun h => htwo ⟨n,hn,h⟩)

end MCWDClassification
