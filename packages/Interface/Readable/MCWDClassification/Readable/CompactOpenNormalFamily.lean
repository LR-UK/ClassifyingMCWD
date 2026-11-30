module
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
@[expose] public section
noncomputable section
open Set Filter Topology TopologicalSpace
namespace MCWDClassification

/-- For an indexed family, subsequences indexed by increasing natural numbers
already test relative compactness of the entire range. -/
theorem isCompact_closure_range_iff_subsequences
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] (f : ℕ → X) :
    IsCompact (closure (range f)) ↔
      ∀ k : ℕ → ℕ, StrictMono k →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ a : X,
          Tendsto (fun n => f (k (j n))) atTop (𝓝 a) := by
  classical
  constructor
  · intro h k hk
    obtain ⟨a, _, j, hj, ha⟩ :=
      h.tendsto_subseq (fun n => subset_closure (mem_range_self (k n)))
    exact ⟨j, hj, a, ha⟩
  · intro h
    have any_indices (k : ℕ → ℕ) :
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ a : X,
          Tendsto (fun n => f (k (j n))) atTop (𝓝 a) := by
      by_cases hr : ∃ m, ∃ᶠ n in atTop, k n = m
      · obtain ⟨m, hm⟩ := hr
        obtain ⟨j, hj, heq⟩ := extraction_of_frequently_atTop hm
        refine ⟨j, hj, f m, ?_⟩
        simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => f m) atTop (𝓝 (f m)))
      · have ht : Tendsto k atTop atTop := by
          apply tendsto_atTop.2
          intro b
          have hne : ∀ i ∈ Finset.range b, ∀ᶠ n in atTop, k n ≠ i := by
            intro i hi
            exact not_frequently.mp (fun hh => hr ⟨i, hh⟩)
          filter_upwards [eventually_all_finset (Finset.range b) |>.mpr hne] with n hn
          by_contra hb
          exact hn (k n) (Finset.mem_range.mpr (Nat.lt_of_not_ge hb)) rfl
        obtain ⟨j, hj, hkj⟩ := strictMono_subseq_of_tendsto_atTop ht
        obtain ⟨l, hl, a, ha⟩ := h (k ∘ j) hkj
        exact ⟨j ∘ l, hj.comp hl, a, ha⟩
    let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    apply IsSeqCompact.isCompact
    intro x hx
    have approx (n : ℕ) : ∃ m : ℕ, dist (x n) (f m) < 1 / ((n : ℝ) + 1) := by
      obtain ⟨y, ⟨m, rfl⟩, hy⟩ :=
        Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨m, hy⟩
    choose k hk using approx
    obtain ⟨j, hj, a, ha⟩ := any_indices k
    have hd : Tendsto (fun n => dist (f (k n)) (x n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => dist_nonneg)
        (fun n => (dist_comm _ _).trans_le (hk n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hxj : Tendsto (fun n => x (j n)) atTop (𝓝 a) :=
      ha.congr_dist (hd.comp hj.tendsto_atTop)
    exact ⟨a, isClosed_closure.mem_of_tendsto hxj (Eventually.of_forall (fun n => hx (j n))),
      j, hj, hxj⟩

/-- In the compact-open topology on continuous maps, relative compactness is
the locally uniform subsequence criterion used by the existing dynamics proofs. -/
theorem continuousMap_isCompact_closure_range_iff
    {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [SigmaCompactSpace X] [UniformSpace Y] [MetrizableSpace Y]
    (f : ℕ → C(X, Y)) :
    IsCompact (closure (range f)) ↔
      ∀ k : ℕ → ℕ, StrictMono k →
        ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ a : C(X, Y),
          TendstoLocallyUniformly (fun n x => f (k (j n)) x) a atTop := by
  simp only [isCompact_closure_range_iff_subsequences,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
end MCWDClassification
