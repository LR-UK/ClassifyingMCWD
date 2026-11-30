module
public import MCWDClassification.External.WanderingDynamics.TriangleInduction

@[expose] public section

open Set
open scoped ContDiff

namespace WanderingDynamics

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {T : InfiniteTriangle Φ}

/-- Row n starts with its terminal identity coordinate at level n. -/
noncomputable def coordinateRow
    (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) : ℂ ≃ₜ ℂ :=
  (S (n + i)).coordinateAt n

theorem coordinateRow_zero (S : (k : ℕ) → TriangleState (T.finitePart k)) (n : ℕ) :
    coordinateRow S n 0 = Homeomorph.refl ℂ := by
  simpa only [coordinateRow, Nat.add_zero] using (S n).coordinateAt_terminal

theorem coordinateRow_smooth (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) :
    ContDiff ℝ ∞ (coordinateRow S n i : ℂ → ℂ) := by
  have hn : n ≤ n + i := Nat.le_add_right n i
  simpa only [coordinateRow, TriangleState.coordinateAt, dite_eq_left hn] using
    (S (n + i)).smooth ⟨n, Nat.lt_succ_of_le hn⟩

theorem coordinateRow_smooth_inverse
    (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) :
    ContDiff ℝ ∞ ((coordinateRow S n i).symm : ℂ → ℂ) := by
  have hn : n ≤ n + i := Nat.le_add_right n i
  simpa only [coordinateRow, TriangleState.coordinateAt, dite_eq_left hn] using
    (S (n + i)).smooth_inverse ⟨n, Nat.lt_succ_of_le hn⟩

theorem coordinateRow_analytic (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) :
    AnalyticOnNhd ℂ (coordinateRow S n i : ℂ → ℂ) (Φ.compactSet n) := by
  have hn : n ≤ n + i := Nat.le_add_right n i
  simpa only [coordinateRow, TriangleState.coordinateAt, dite_eq_left hn] using
    (S (n + i)).analytic ⟨n, Nat.lt_succ_of_le hn⟩

theorem coordinateRow_fixes_marks (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) :
    EqOn (coordinateRow S n i : ℂ → ℂ) id (Φ.marks n) := by
  intro c hc
  have hn : n ≤ n + i := Nat.le_add_right n i
  simpa only [coordinateRow, TriangleState.coordinateAt, dite_eq_left hn, id_eq] using
    (S (n + i)).fixes_marks ⟨n, Nat.lt_succ_of_le hn⟩ c hc

theorem coordinateRow_identity_outside
    (S : (k : ℕ) → TriangleState (T.finitePart k)) (n i : ℕ) :
    EqOn (coordinateRow S n i : ℂ → ℂ) id (T.neighborhood n).carrierᶜ := by
  cases i with
  | zero =>
    rw [coordinateRow_zero]
    intro z _
    rfl
  | succ i =>
    have hn : n < n + (i + 1) := by omega
    intro z hz
    have H := (S (n + (i + 1))).identity_outside ⟨n, hn⟩ z hz
    simpa only [coordinateRow,
      (S (n + (i + 1))).coordinateAt_castSucc ⟨n, hn⟩, id_eq] using H

/-- The state increment bound becomes the usual successive-difference bound
after reindexing a fixed row from its initial identity map. -/
theorem coordinateRow_increment
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (m : ℕ → ℕ → ℕ) (ε : ℕ → ℕ → ℝ)
    (hstep : ∀ k (n : Fin (k + 1)),
      FunctionTheory.finiteSmoothNormOn (m k n)
        (fun z => (S (k + 1)).coordinate n.castSucc z - (S k).coordinate n z) univ <
          ENNReal.ofReal (ε k n)) (n i : ℕ) :
    FunctionTheory.finiteSmoothNormOn (m (n + i) n)
      (fun z => coordinateRow S n (i + 1) z - coordinateRow S n i z) univ <
        ENNReal.ofReal (ε (n + i) n) := by
  have hn : n ≤ n + i := Nat.le_add_right n i
  let j : Fin (n + i + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have H := hstep (n + i) j
  have Hold : (S (n + i)).coordinateAt n = (S (n + i)).coordinate j :=
    (S (n + i)).coordinateAt_eq j
  have Hnew : (S (n + i + 1)).coordinateAt n =
      (S (n + i + 1)).coordinate j.castSucc :=
    (S (n + i + 1)).coordinateAt_castSucc j
  have HoldRow : coordinateRow S n i = (S (n + i)).coordinate j := Hold
  have Hindex : n + (i + 1) = n + i + 1 := by omega
  have HnewRow : coordinateRow S n (i + 1) = (S (n + i + 1)).coordinate j.castSucc :=
    (congrArg (fun k => (S k).coordinateAt n) Hindex).trans Hnew
  simpa only [HnewRow, HoldRow, j] using H

end WanderingDynamics
