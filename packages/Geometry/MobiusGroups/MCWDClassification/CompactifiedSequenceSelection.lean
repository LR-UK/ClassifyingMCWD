module
public import MCWDClassification.CompactifiedConvergence
public import MCWDClassification.Definitions
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Function Metric Topology TopologicalSpace Filter
noncomputable section
namespace MCWDClassification
variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

omit [LocallyCompactSpace X] in
/-- Approximate a finite limit point along every index. Nonemptiness is explicit,
so the construction does not silently alter Definition 2.7. -/
theorem compactified_exists_approximating_sequence {F : ℕ → Closeds X} {F₀ : Closeds X}
    (hF : Tendsto (fun n => compactifyClosedSet (F n)) atTop (𝓝 (compactifyClosedSet F₀)))
    (hne : ∀ n, (F n : Set X).Nonempty) {a : X} (ha : a ∈ F₀) :
    ∃ x : ℕ → X, (∀ n, x n ∈ F n) ∧ Tendsto x atTop (𝓝 a) := by
  have hInf : Tendsto (fun n => infDist a (F n : Set X)) atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [compactified_eventually_meets hF ha isOpen_ball (mem_ball_self hε)]
      with n hn
    obtain ⟨x, hx, hball⟩ := hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact (infDist_le_dist_of_mem hx).trans_lt (mem_ball'.mp hball)
  have hex : ∀ n : ℕ, ∃ x ∈ F n,
      dist a x < infDist a (F n : Set X) + 1 / ((n : ℝ) + 1) := by
    intro n
    apply (infDist_lt_iff (hne n)).mp
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose x hx hdist using hex
  refine ⟨x, hx, ?_⟩
  have ht : Tendsto (fun n => dist a (x n)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      (by simpa only [zero_add] using hInf.add tendsto_one_div_add_atTop_nhds_zero_nat)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_comm] using ht

/-- Compactified convergence implies the paper's two clauses for sequences
of nonempty closed sets, in particular sequences of closed subgroups. -/
theorem compactified_implies_geometric {F : ℕ → Closeds X} {F₀ : Closeds X}
    (hF : Tendsto (fun n => compactifyClosedSet (F n)) atTop (𝓝 (compactifyClosedSet F₀)))
    (hne : ∀ n, (F n : Set X).Nonempty) :
    GeometricallyConverges (fun n => (F n : Set X)) (F₀ : Set X) := by
  constructor
  · intro k hk x a hx ht
    exact compactified_upper_limit hF hk hx ht
  · intro a ha
    exact compactified_exists_approximating_sequence hF hne ha

end MCWDClassification
