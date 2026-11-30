module
public import MCWDClassification.External.WanderingDynamics.FiniteRows
public import MCWDClassification.External.WanderingDynamics.TriangleRowLimits
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics.InfiniteTriangle

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem}

/-- A row indexed by absolute column number, with unused early entries
given by the existing finite-triangle reference convention. -/
noncomputable def columnRow (T : InfiniteTriangle Φ) (n j : ℕ) : ℂ → ℂ :=
  (T.finitePart j).referenceMap n

theorem rowDomainAt_finitePart (T : InfiniteTriangle Φ) {j n : ℕ} (hn : n < j) :
    (T.finitePart j).rowDomainAt n = (T.neighborhood n).carrier := by
  simp only [FiniteTriangle.rowDomainAt, dite_eq_left hn, InfiniteTriangle.finitePart]

theorem rowFunction_eq_columnRow (T : InfiniteTriangle Φ) (n i : ℕ) :
    T.rowFunction n i = T.columnRow n (n + i + 1) := by
  have hn : n < n + i + 1 := by omega
  simp only [columnRow, FiniteTriangle.referenceMap, dite_eq_left hn,
    T.currentEval_finitePart, rowFunction]

theorem columnRow_increment (T : InfiniteTriangle Φ) {n k : ℕ} (hn : n < k)
    {b : ℝ} (hb : (T.finitePart (k + 1)).ColumnClose b)
    {z : ℂ} (hz : z ∈ (T.neighborhood n).carrier) :
    ‖T.columnRow n k z - T.columnRow n (k + 1) z‖ ≤ b := by
  have H := hb ⟨n, by omega⟩ z hz
  change ‖((T.finitePart (k + 1)).restrict k (Nat.le_succ k)).referenceMap n z -
    (T.finitePart (k + 1)).currentEval ⟨n, by omega⟩ z‖ ≤ b at H
  rw [T.restrict_finitePart (Nat.le_succ k)] at H
  simpa only [columnRow, FiniteTriangle.referenceMap_fin
    (T.finitePart (k + 1)) ⟨n, by omega⟩] using H

/-- Uniform row convergence also gives convergence in the absolute column index. -/
theorem columnRow_tendsto (T : InfiniteTriangle Φ) (n : ℕ) {f : ℂ → ℂ}
    (hf : TendstoUniformlyOn (T.rowFunction n) f atTop (T.neighborhood n).carrier)
    {z : ℂ} (hz : z ∈ (T.neighborhood n).carrier) :
    Tendsto (fun j => T.columnRow n j z) atTop (𝓝 (f z)) := by
  apply (tendsto_add_atTop_iff_nat (n + 1)).mp
  have H := hf.tendsto_at hz
  have heq : (fun i => T.rowFunction n i z) =
      (fun i => T.columnRow n (i + (n + 1)) z) := by
    funext i
    rw [T.rowFunction_eq_columnRow]
    exact congrArg (fun j => T.columnRow n j z) (by omega)
  rwa [heq] at H

/-- Future columns obeying the reserved geometric budget stay within the
original tolerance of that column even after taking the holomorphic limit. -/
theorem columnRow_limit_bound (T : InfiniteTriangle Φ) {n j : ℕ} (hn : n < j)
    {ρ : ℝ}
    (hb : ∀ k, j ≤ k → (T.finitePart (k + 1)).ColumnClose (ρ / 2 / 2 ^ (k - j)))
    {f : ℂ → ℂ}
    (hf : TendstoUniformlyOn (T.rowFunction n) f atTop (T.neighborhood n).carrier)
    {z : ℂ} (hz : z ∈ (T.neighborhood n).carrier) :
    ‖T.columnRow n j z - f z‖ ≤ ρ := by
  have Hstep : ∀ i, dist (T.columnRow n (i + j) z)
      (T.columnRow n ((i + 1) + j) z) ≤ ρ / 2 / 2 ^ i := by
    intro i
    have H := T.columnRow_increment (n := n) (k := i + j) (by omega)
      (hb (i + j) (by omega)) hz
    simpa only [dist_eq_norm, Nat.add_sub_cancel, Nat.add_right_comm i j 1] using H
  have Hlim := (T.columnRow_tendsto n hf hz).comp (tendsto_add_atTop_nat j)
  have H := dist_le_of_le_geometric_two_of_tendsto₀ Hstep Hlim
  simpa only [zero_add, dist_eq_norm] using H

end WanderingDynamics.InfiniteTriangle
