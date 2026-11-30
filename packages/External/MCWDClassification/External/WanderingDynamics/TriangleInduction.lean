module
public import MCWDClassification.External.WanderingDynamics.TriangleStep
public import MCWDClassification.External.WanderingDynamics.AdaptiveSelection

@[expose] public section

open Set
open scoped ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- The finite holomorphic triangle problem, including quantitative relations
between successive coordinate states. -/
noncomputable def triangleAdaptiveProblem (Φ : MarkedHolomorphicSystem)
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ) : AdaptiveProblem where
  History k := FiniteTriangle Φ k
  Extra k := ModelNeighborhood Φ k
  State _ T := TriangleState T
  truncate k T := T.restrict k (Nat.le_succ k)
  extra k T := T.neighborhood (Fin.last k)
  close _ T δ := T.ColumnClose δ
  relates k _ _ S S' := ∀ n : Fin (k + 1),
    FunctionTheory.finiteSmoothNormOn (m k n)
      (fun z => S'.coordinate n.castSucc z - S.coordinate n z) univ <
        ENNReal.ofReal (ε k n)
  initial T := TriangleState.initial T

/-- Choose the finite transition before seeing the next approximation column. -/
noncomputable def triangleAdaptiveStep (Φ : MarkedHolomorphicSystem)
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (k : ℕ) (T : FiniteTriangle Φ k) (S : TriangleState T)
    (U : ModelNeighborhood Φ k) :
    AdaptiveStep (triangleAdaptiveProblem Φ m ε) k T S U := by
  classical
  let H := S.exists_next_state U (m k) (ε k) (hε k)
  exact {
    tolerance := Classical.choose H
    positive := (Classical.choose_spec H).1
    next T' hp hu hc := Classical.choose ((Classical.choose_spec H).2 T' hp hu hc)
    related T' hp hu hc := Classical.choose_spec ((Classical.choose_spec H).2 T' hp hu hc)
  }

/-- A priori adaptive tolerances produce the full sequence of finite
conjugacies for every admissible infinite triangle. Derivative orders and
error budgets may vary by row and stage, and the function-error tolerances
obey any prescribed positive bound. The subsequent limit theorem supplies
the infinite conjugacy; it is not assumed in this statement. -/
theorem exists_adaptive_triangle_states
    (Φ : MarkedHolomorphicSystem) (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (bound : ℕ → ℝ) (hbound : ∀ k, 0 < bound k) :
    ∃ δ : (k : ℕ) → FiniteTriangle Φ k → ModelNeighborhood Φ k → ℝ,
      (∀ k T U, 0 < δ k T U) ∧
      (∀ k T U, δ k T U ≤ bound k) ∧
      ∀ T : InfiniteTriangle Φ,
        (∀ k, (T.finitePart (k + 1)).ColumnClose
          (δ k (T.finitePart k) (T.neighborhood k))) →
        ∃ S : (k : ℕ) → TriangleState (T.finitePart k),
          S 0 = TriangleState.initial (T.finitePart 0) ∧
          ∀ k (n : Fin (k + 1)),
            FunctionTheory.finiteSmoothNormOn (m k n)
              (fun z => (S (k + 1)).coordinate n.castSucc z - (S k).coordinate n z) univ <
                ENNReal.ofReal (ε k n) := by
  let P := triangleAdaptiveProblem Φ m ε
  obtain ⟨δ, hδ, hδb, Hδ⟩ := P.exists_bounded_adaptive_tolerances bound hbound
    (fun k T' δ δ' h H => H.mono h) (triangleAdaptiveStep Φ m ε hε)
  refine ⟨δ, hδ, hδb, ?_⟩
  intro T hT
  exact Hδ (fun k => T.finitePart k) (fun k => rfl) hT

end WanderingDynamics
