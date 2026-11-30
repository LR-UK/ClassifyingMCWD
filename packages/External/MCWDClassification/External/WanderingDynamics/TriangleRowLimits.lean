module
public import MCWDClassification.External.WanderingDynamics.TriangleInduction
public import FunctionTheory.Analytic.SequenceLimit

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics.InfiniteTriangle

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem}

/-- An internal representative of one row, indexed from its first entry. -/
noncomputable def rowFunction (T : InfiniteTriangle Φ) (n i : ℕ) : ℂ → ℂ :=
  FunctionTheory.domainExtension (T.map n (n + i + 1) (by omega))

theorem rowFunction_analytic (T : InfiniteTriangle Φ) (n i : ℕ) :
    AnalyticOnNhd ℂ (T.rowFunction n i) (T.neighborhood n).carrier :=
  ((T.holomorphic n (n + i + 1) (by omega)).differentiableOn_extension
    (T.neighborhood n).isOpen).analyticOnNhd (T.neighborhood n).isOpen

theorem currentEval_finitePart (T : InfiniteTriangle Φ) (k : ℕ) (n : Fin k) :
    (T.finitePart k).currentEval n =
      FunctionTheory.domainExtension (T.map n k n.isLt) := by
  simp only [FiniteTriangle.currentEval, FiniteTriangle.currentMap,
    InfiniteTriangle.finitePart, Fin.val_last]

/-- The adaptive column bound gives a summable error bound in each fixed row. -/
theorem rowFunction_increment_bound (T : InfiniteTriangle Φ) (b : ℕ → ℝ)
    (hb : ∀ k, (T.finitePart (k + 1)).ColumnClose (b k)) (n i : ℕ)
    {z : ℂ} (hz : z ∈ (T.neighborhood n).carrier) :
    ‖T.rowFunction n (i + 1) z - T.rowFunction n i z‖ ≤ b (n + i + 1) := by
  let k := n + i + 1
  have hnk : n < k := by dsimp [k]; omega
  have H := hb k ⟨n, by omega⟩ z hz
  change ‖((T.finitePart (k + 1)).restrict k (Nat.le_succ k)).referenceMap n z -
    (T.finitePart (k + 1)).currentEval ⟨n, by omega⟩ z‖ ≤ b k at H
  rw [T.restrict_finitePart (Nat.le_succ k)] at H
  rw [FiniteTriangle.referenceMap, dite_eq_left hnk] at H
  have H' : ‖T.rowFunction n i z - T.rowFunction n (i + 1) z‖ ≤ b (n + i + 1) := by
    have hlevel : n + (i + 1) + 1 = n + i + 1 + 1 := by omega
    have hindex : (⟨n + (i + 1) + 1, by omega⟩ : {j : ℕ // n < j}) =
        ⟨n + i + 1 + 1, by omega⟩ := Subtype.ext hlevel
    have hmap := congrArg
      (fun q : {j : ℕ // n < j} => FunctionTheory.domainExtension (T.map n q q.property)) hindex
    simp only [rowFunction]
    rw [hmap]
    simpa only [T.currentEval_finitePart, k] using H
  simpa only [norm_sub_rev] using H'

/-- Every row of a triangle with summably close columns has a uniform
holomorphic limit on its whole working domain. -/
theorem exists_analytic_row_limit (T : InfiniteTriangle Φ) (b : ℕ → ℝ)
    (hb : Summable b) (hclose : ∀ k, (T.finitePart (k + 1)).ColumnClose (b k))
    (n : ℕ) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (T.neighborhood n).carrier ∧
      TendstoUniformlyOn (T.rowFunction n) f atTop (T.neighborhood n).carrier := by
  apply FunctionTheory.exists_analytic_uniform_limit_of_summable_increments
    (T.neighborhood n).isOpen (T.rowFunction n) (T.rowFunction_analytic n)
    (fun i => b (n + i + 1))
  · exact hb.comp_injective (fun i j h => by omega)
  · intro i z hz
    exact T.rowFunction_increment_bound b hclose n i hz

end WanderingDynamics.InfiniteTriangle
