module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

@[expose] public section
open Set Metric Filter
open scoped Topology
namespace MCWDClassification

/-- If each newly deleted part avoids the next inner disc, all later stages
agree with the current stage on that disc. This is the local finiteness
argument in the final paragraph of Proposition 7.1. -/
theorem deleted_stages_stabilise_on_inner_disc
    (A : ℕ → Set ℂ) (r : ℕ → ℝ) (hA : Monotone A) (hr : Monotone r)
    (hnew : ∀ n, Disjoint (A (n + 1) \ A n) (ball (0 : ℂ) (r (n + 1))))
    (N m : ℕ) (hNm : N ≤ m) :
    A m ∩ ball (0 : ℂ) (r N) = A N ∩ ball (0 : ℂ) (r N) := by
  induction m, hNm using Nat.le_induction with
  | base => rfl
  | succ m hNm ih =>
    ext z
    constructor
    · rintro ⟨hz, hzr⟩
      have hzold : z ∈ A m := by
        by_contra hn
        exact disjoint_left.mp (hnew m) ⟨hz, hn⟩
          (ball_subset_ball (hr (by omega : N ≤ m + 1)) hzr)
      exact ih.subset ⟨hzold, hzr⟩
    · rintro ⟨hz, hzr⟩
      exact ⟨hA (by omega) hz, hzr⟩

/-- The infinite deleted union has exactly the finite current trace on a
fixed inner disc. No closedness of set differences is assumed. -/
theorem deleted_union_trace_eq_stage
    (A : ℕ → Set ℂ) (r : ℕ → ℝ) (hA : Monotone A) (hr : Monotone r)
    (hnew : ∀ n, Disjoint (A (n + 1) \ A n) (ball (0 : ℂ) (r (n + 1))))
    (N : ℕ) :
    (⋃ n, A n) ∩ ball (0 : ℂ) (r N) = A N ∩ ball (0 : ℂ) (r N) := by
  ext z
  constructor
  · rintro ⟨hz, hzr⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    by_cases hNm : N ≤ m
    · exact (deleted_stages_stabilise_on_inner_disc A r hA hr hnew N m hNm).subset ⟨hm, hzr⟩
    · exact ⟨hA (by omega) hm, hzr⟩
  · rintro ⟨hz, hzr⟩
    exact ⟨mem_iUnion.mpr ⟨N, hz⟩, hzr⟩

/-- The punctured domain is the union of its finite-stage open pieces.
This proves the openness assertion at the end of Proposition 7.1 once
the source induction's finite-stage invariants have been established. -/
theorem deleted_domain_eq_iUnion_finite_stages
    (A : ℕ → Set ℂ) (r : ℕ → ℝ) (hA : Monotone A) (hr : Monotone r)
    (hr1 : ∀ n, r n < 1) (ht : Tendsto r atTop (𝓝 1))
    (hnew : ∀ n, Disjoint (A (n + 1) \ A n) (ball (0 : ℂ) (r (n + 1)))) :
    ball (0 : ℂ) 1 \ (⋃ n, A n) = ⋃ n, ball (0 : ℂ) (r n) \ A n := by
  ext z
  constructor
  · rintro ⟨hz, hzA⟩
    have hlt : ∀ᶠ n in atTop, ‖z‖ < r n :=
      ht.eventually (lt_mem_nhds (mem_ball_zero_iff.mp hz))
    obtain ⟨n, hn⟩ := hlt.exists
    exact mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr hn,
      fun h => hzA (mem_iUnion.mpr ⟨n, h⟩)⟩
  · intro hz
    obtain ⟨n, hzr, hzA⟩ := mem_iUnion.mp hz
    refine ⟨ball_subset_ball (hr1 n).le hzr, ?_⟩
    intro hUnion
    exact hzA ((deleted_union_trace_eq_stage A r hA hr hnew n).subset ⟨hUnion, hzr⟩).1

theorem isOpen_deleted_domain
    (A : ℕ → Set ℂ) (r : ℕ → ℝ) (hA : Monotone A) (hr : Monotone r)
    (hr1 : ∀ n, r n < 1) (ht : Tendsto r atTop (𝓝 1))
    (hclosed : ∀ n, IsClosed (A n))
    (hnew : ∀ n, Disjoint (A (n + 1) \ A n) (ball (0 : ℂ) (r (n + 1)))) :
    IsOpen (ball (0 : ℂ) 1 \ (⋃ n, A n)) := by
  rw [deleted_domain_eq_iUnion_finite_stages A r hA hr hr1 ht hnew]
  exact isOpen_iUnion fun n => isOpen_ball.sdiff (hclosed n)

end MCWDClassification
