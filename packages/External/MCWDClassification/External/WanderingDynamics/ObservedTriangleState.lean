module
public import MCWDClassification.External.WanderingDynamics.PreimageObservation
public import MCWDClassification.External.WanderingDynamics.TriangleInduction

@[expose] public section

open Set
open scoped ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- A finite conjugacy together with previously reserved error tolerances.
Entries at future indices have no mathematical significance. -/
structure ObservedTriangleState {Φ : MarkedHolomorphicSystem} {k : ℕ}
    (T : FiniteTriangle Φ k) where
  conjugacy : TriangleState T
  threshold : ℕ → ℝ
  threshold_pos : ∀ j, 0 < threshold j

namespace ObservedTriangleState

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

/-- Save the new observation without changing any earlier reserved tolerance. -/
noncomputable def nextThreshold (K : InvariantCompacts Φ)
    (S : ObservedTriangleState T) : ℕ → ℝ :=
  Function.update S.threshold k (preimageObservation K T S.conjugacy).mapTolerance

theorem nextThreshold_pos (K : InvariantCompacts Φ)
    (S : ObservedTriangleState T) (j : ℕ) : 0 < S.nextThreshold K j := by
  classical
  by_cases hj : j = k
  · subst j
    simpa only [nextThreshold, Function.update_self] using
      (preimageObservation K T S.conjugacy).map_pos
  · simpa only [nextThreshold, Function.update_of_ne hj] using S.threshold_pos j

theorem nextThreshold_self (K : InvariantCompacts Φ)
    (S : ObservedTriangleState T) :
    S.nextThreshold K k = (preimageObservation K T S.conjugacy).mapTolerance := by
  classical
  simp only [nextThreshold, Function.update_self]

theorem nextThreshold_of_ne (K : InvariantCompacts Φ)
    (S : ObservedTriangleState T) {j : ℕ} (hj : j ≠ k) :
    S.nextThreshold K j = S.threshold j := by
  classical
  simp only [nextThreshold, Function.update_of_ne hj]

end ObservedTriangleState

/-- In addition to smooth coordinate increments, each transition preserves the
finite record and respects every previously reserved map-error budget. -/
noncomputable def observedTriangleProblem (Φ : MarkedHolomorphicSystem)
    (K : InvariantCompacts Φ) (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ) :
    AdaptiveProblem where
  History k := FiniteTriangle Φ k
  Extra k := ModelNeighborhood Φ k
  State _ T := ObservedTriangleState T
  truncate k T := T.restrict k (Nat.le_succ k)
  extra k T := T.neighborhood (Fin.last k)
  close _ T δ := T.ColumnClose δ
  relates k _ T' S S' :=
    (∀ n : Fin (k + 1),
      FunctionTheory.finiteSmoothNormOn (m k n)
        (fun z => S'.conjugacy.coordinate n.castSucc z - S.conjugacy.coordinate n z) univ <
          ENNReal.ofReal (ε k n)) ∧
    S'.threshold = S.nextThreshold K ∧
    ∀ j ≤ k, T'.ColumnClose (S'.threshold j / 2 / 2 ^ (k - j))
  initial T := ⟨TriangleState.initial T, fun _ => 1, fun _ => zero_lt_one⟩

/-- All finitely many old requirements can be met while performing the next
smooth conjugacy correction. The tolerance is fixed before the new column. -/
noncomputable def observedTriangleStep (Φ : MarkedHolomorphicSystem)
    (K : InvariantCompacts Φ) (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ k n, n ≤ k → 0 < ε k n)
    (k : ℕ) (T : FiniteTriangle Φ k) (S : ObservedTriangleState T)
    (U : ModelNeighborhood Φ k) :
    AdaptiveStep (observedTriangleProblem Φ K m ε) k T S U := by
  classical
  let A := triangleAdaptiveStep Φ m ε hε k T S.conjugacy U
  have HB : ∀ j : Fin (k + 1), (0 : ℝ) <
      S.nextThreshold K j / 2 / 2 ^ (k - j) := by
    intro j
    exact div_pos (div_pos (S.nextThreshold_pos K j) (by norm_num))
      (pow_pos (by norm_num) _)
  let Hex := Pi.exists_forall_pos_add_lt
    (x := fun _ : Fin (k + 1) => (0 : ℝ))
    (y := fun j => S.nextThreshold K j / 2 / 2 ^ (k - j)) HB
  let b := Classical.choose Hex
  have hb : 0 < b := (Classical.choose_spec Hex).1
  have Hb : ∀ j : Fin (k + 1), b ≤ S.nextThreshold K j / 2 / 2 ^ (k - j) := by
    intro j
    have H := (Classical.choose_spec Hex).2 j
    simpa only [b, zero_add] using H.le
  refine {
    tolerance := min A.tolerance b
    positive := lt_min A.positive hb
    next := fun T' hp hu hc =>
      ⟨A.next T' hp hu (hc.mono (min_le_left _ _)),
        S.nextThreshold K, S.nextThreshold_pos K⟩
    related := ?_
  }
  intro T' hp hu hc
  refine ⟨A.related T' hp hu (hc.mono (min_le_left _ _)), rfl, ?_⟩
  intro j hj
  exact hc.mono ((min_le_right _ _).trans (Hb ⟨j, Nat.lt_succ_of_le hj⟩))

end WanderingDynamics
