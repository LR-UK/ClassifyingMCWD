module
public import MCWDClassification.External.WanderingDynamics.ObservedTriangleState
public import MCWDClassification.External.WanderingDynamics.SelectedStates

@[expose] public section

open Set

namespace WanderingDynamics

set_option autoImplicit false

/-- Once stored, each observation tolerance is retained at every later level. -/
theorem observed_threshold_persistence
    {Φ : MarkedHolomorphicSystem} (K : InvariantCompacts Φ)
    (T : InfiniteTriangle Φ)
    (R : (k : ℕ) → ObservedTriangleState (T.finitePart k))
    (hR : ∀ k, (R (k + 1)).threshold = (R k).nextThreshold K) :
    ∀ k j, j < k → (R k).threshold j =
      (preimageObservation K (T.finitePart j) (R j).conjugacy).mapTolerance := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases h : j = k
    · subst j
      rw [hR k, ObservedTriangleState.nextThreshold_self]
    · have hjk : j < k := by omega
      rw [hR k, ObservedTriangleState.nextThreshold_of_ne K (R k) h]
      exact ih j hjk

/-- The target tolerance is a function of the finite history, including
inadmissible histories where a harmless positive default is used. -/
noncomputable def observedTargetTolerance
    (Φ : MarkedHolomorphicSystem) (K : InvariantCompacts Φ)
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (j : ℕ) (T : FiniteTriangle Φ j) : ℝ :=
  match (observedTriangleProblem Φ K m ε).selection
    (observedTriangleStep Φ K m ε hε) j T with
  | none => 1
  | some R => (preimageObservation K T R.conjugacy).targetTolerance

theorem observedTargetTolerance_pos
    (Φ : MarkedHolomorphicSystem) (K : InvariantCompacts Φ)
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (j : ℕ) (T : FiniteTriangle Φ j) :
    0 < observedTargetTolerance Φ K m ε hε j T := by
  cases h : (observedTriangleProblem Φ K m ε).selection
      (observedTriangleStep Φ K m ε hε) j T with
  | none => simp only [observedTargetTolerance, h]; exact zero_lt_one
  | some R =>
    simpa only [observedTargetTolerance, h] using
      (preimageObservation K T R.conjugacy).target_pos

/-- Adaptive conjugacies can simultaneously preserve all preimage observations.
Both tolerance functions are chosen before the infinite triangle or target sets. -/
theorem exists_observed_triangle_states
    (Φ : MarkedHolomorphicSystem) (K : InvariantCompacts Φ)
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (bound : ℕ → ℝ) (hbound : ∀ k, 0 < bound k) :
    ∃ (δ : (k : ℕ) → FiniteTriangle Φ k → ModelNeighborhood Φ k → ℝ)
      (δhat : (j : ℕ) → FiniteTriangle Φ j → ℝ),
      (∀ k T U, 0 < δ k T U) ∧
      (∀ k T U, δ k T U ≤ bound k) ∧
      (∀ j T, 0 < δhat j T) ∧
      ∀ T : InfiniteTriangle Φ,
        (∀ k, (T.finitePart (k + 1)).ColumnClose
          (δ k (T.finitePart k) (T.neighborhood k))) →
        ∃ S : (k : ℕ) → TriangleState (T.finitePart k),
          S 0 = TriangleState.initial (T.finitePart 0) ∧
          (∀ k (n : Fin (k + 1)),
            FunctionTheory.finiteSmoothNormOn (m k n)
              (fun z => (S (k + 1)).coordinate n.castSucc z - (S k).coordinate n z) univ <
                ENNReal.ofReal (ε k n)) ∧
          (∀ j, δhat j (T.finitePart j) =
            (preimageObservation K (T.finitePart j) (S j)).targetTolerance) ∧
          ∀ j k, j ≤ k → (T.finitePart (k + 1)).ColumnClose
            ((preimageObservation K (T.finitePart j) (S j)).mapTolerance / 2 / 2 ^ (k - j)) := by
  classical
  let P := observedTriangleProblem Φ K m ε
  let step := observedTriangleStep Φ K m ε hε
  let δ := fun k T U => min (P.tolerance step k T U) (bound k)
  refine ⟨δ, observedTargetTolerance Φ K m ε hε,
    (fun k T U => lt_min (P.tolerance_pos step k T U) (hbound k)),
    (fun k T U => min_le_right _ _),
    observedTargetTolerance_pos Φ K m ε hε, ?_⟩
  intro T hT
  obtain ⟨R, hselected, hzero, hrel⟩ := P.exists_selected_states step
    (fun k => T.finitePart k) (fun _ => rfl)
    (fun k => (hT k).mono (min_le_left _ _))
  have hupdate : ∀ k, (R (k + 1)).threshold = (R k).nextThreshold K :=
    fun k => (hrel k).2.1
  refine ⟨fun k => (R k).conjugacy, ?_, (fun k => (hrel k).1), ?_, ?_⟩
  · exact congrArg ObservedTriangleState.conjugacy hzero
  · intro j
    simp only [observedTargetTolerance, show
      (observedTriangleProblem Φ K m ε).selection
        (observedTriangleStep Φ K m ε hε) j (T.finitePart j) = some (R j)
      from hselected j]
  · intro j k hj
    have H := (hrel k).2.2 j hj
    rw [observed_threshold_persistence K T R hupdate (k + 1) j (by omega)] at H
    exact H

end WanderingDynamics
