module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Choose the row index sufficiently slowly that each row's eventual
condition holds on the diagonal, as in Lemma 4.3, original lines 734--739. -/
theorem exists_slow_index (P : ℕ → ℕ → Prop)
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ n, k n ≤ n) ∧
      ∀ᶠ n in atTop, P (k n) n := by
  classical
  choose N hN using fun k => eventually_atTop.1 (hP k)
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  refine ⟨k, tendsto_atTop.2 ?_, fun n => Nat.findGreatest_le n, ?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop (max b (N b))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (k n) n (Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn)

/-- Metric diagonal selection retains eventual membership in the sets C_n.
The row index tends to infinity slowly enough for both membership and the
row's convergence estimate, exactly the diagonal construction used in 4.3. -/
theorem exists_diagonal_selection {X : Type*} [MetricSpace X]
    (C : ℕ → Set X) (a : ℕ → X) (b : ℕ → ℕ → X) (x : X)
    (ha : Tendsto a atTop (𝓝 x))
    (hb : ∀ k, Tendsto (b k) atTop (𝓝 (a k)))
    (hm : ∀ k, ∀ᶠ n in atTop, b k n ∈ C n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      (∀ᶠ n in atTop, b (k n) n ∈ C n) ∧
      Tendsto (fun n => b (k n) n) atTop (𝓝 x) := by
  have hp (k : ℕ) : ∀ᶠ n in atTop,
      b k n ∈ C n ∧ dist (b k n) (a k) < 1 / ((k : ℝ) + 1) := by
    have he : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact (hm k).and ((Metric.tendsto_nhds.1 (hb k)) _ he)
  obtain ⟨k, hk, _, hgood⟩ := exists_slow_index _ hp
  refine ⟨k, hk, hgood.mono (fun _ h => h.1), ?_⟩
  have hd : Tendsto (fun n => dist (b (k n) n) (a (k n))) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hgood.mono fun _ h => h.2.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)
  exact (tendsto_iff_of_dist hd).2 (ha.comp hk)

end MCWDClassification
