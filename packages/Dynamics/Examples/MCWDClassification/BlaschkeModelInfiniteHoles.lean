module
public import MCWDClassification.BlaschkeModelPrefixExtension

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

namespace ModelHolePrefix

theorem parameter_stable (Q : ∀ m, ModelHolePrefix m)
    (hQ : ∀ m, (Q m).Extends (Q (m + 1)))
    {i l n : ℕ} (hil : i < l) (hln : l ≤ n) :
    (Q n).parameter i = (Q l).parameter i := by
  induction n, hln using Nat.le_induction with
  | base => rfl
  | succ n hln ih =>
    exact ((hQ n).1 i (by omega)).trans ih

theorem radius_stable (Q : ∀ m, ModelHolePrefix m)
    (hQ : ∀ m, (Q m).Extends (Q (m + 1)))
    {i l n : ℕ} (hil : i < l) (hln : l ≤ n) :
    (Q n).radius i = (Q l).radius i := by
  induction n, hln using Nat.le_induction with
  | base => rfl
  | succ n hln ih =>
    exact ((hQ n).2.1 i (by omega)).trans ih

theorem holes_mono (Q : ∀ m, ModelHolePrefix m)
    (hQ : ∀ m, (Q m).Extends (Q (m + 1)))
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    ((Q m).holes k).holes ⊆ ((Q n).holes k).holes := by
  induction n, hmn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n hmn ih => exact ih.trans ((hQ n).2.2.1 k (by omega))

end ModelHolePrefix

/-- The actual infinite data of the source construction. They are extracted
from a compatible trajectory of valid finite stages; all parameter/radius
limits and triangular hole invariants are proved for these same choices. -/
theorem exists_model_infinite_holes :
    ∃ a r : ℕ → ℝ, ∃ F : ℕ → ℕ → FiniteDiscHoleFamily,
      (∀ n, a n ∈ Ioo 0 1) ∧ StrictMono a ∧ Tendsto a atTop (𝓝 1) ∧
      (∀ n, r n ∈ Ioo 0 1) ∧ r 0 = 1 / 2 ∧ StrictMono r ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ n, InjOn (modelBlaschkeEval (a n)) (closedBall (0 : ℂ) (r n))) ∧
      (∀ k m, k ≤ m → (F k m).support = ball (0 : ℂ) 1 ∩
        (modelBlaschkeEval (a k)) ⁻¹' (F (k + 1) m).support) ∧
      (∀ k m l, k ≤ m + 1 → m ≤ l → (F k m).holes ⊆ (F k l).holes) ∧
      (∀ k m, k ≤ m → (modelBlaschkeCritical (a k) : ℂ) ∈ (F k m).support) ∧
      (∀ k m, k ≤ m + 1 → (0 : ℂ) ∉ (F k m).support) ∧
      (∀ k m, k ≤ m + 1 → Disjoint ((F k (m + 1)).support \ (F k m).support)
        (ball (0 : ℂ) (r (m + 1)))) ∧
      ∀ m, 0 < m → (modelBlaschkeCritical (a m) : ℂ) ∉ (F m (m - 1)).support := by
  classical
  obtain ⟨Q, _, hQ⟩ := ModelHolePrefix.exists_prefix_sequence
  let a : ℕ → ℝ := fun n => (Q (n + 1)).parameter n
  let r : ℕ → ℝ := fun n => (Q (n + 1)).radius n
  let F : ℕ → ℕ → FiniteDiscHoleFamily := fun k m => (Q (m + 1)).holes k
  have hparam : ∀ k m, k ≤ m → (Q (m + 1)).parameter k = a k := by
    intro k m hkm
    exact ModelHolePrefix.parameter_stable Q hQ (by omega : k < k + 1) (by omega : k + 1 ≤ m + 1)
  have hradius : ∀ k m, k ≤ m → (Q (m + 1)).radius k = r k := by
    intro k m hkm
    exact ModelHolePrefix.radius_stable Q hQ (by omega : k < k + 1) (by omega : k + 1 ≤ m + 1)
  have ha : ∀ n, a n ∈ Ioo 0 1 := fun n => (Q (n + 1)).parameter_mem n (by omega)
  have hr : ∀ n, r n ∈ Ioo 0 1 := fun n => (Q (n + 1)).radius_mem n (by omega)
  have haStrict : StrictMono a := by
    intro i j hij
    calc
      a i = (Q (j + 1)).parameter i := (hparam i j hij.le).symm
      _ < (Q (j + 1)).parameter j := (Q (j + 1)).parameter_strict i j hij (by omega)
      _ = a j := rfl
  have hrStrict : StrictMono r := by
    intro i j hij
    calc
      r i = (Q (j + 1)).radius i := (hradius i j hij.le).symm
      _ < (Q (j + 1)).radius j := (Q (j + 1)).radius_strict i j hij (by omega)
      _ = r j := rfl
  have haLower : ∀ n, modelHoleLowerBound n < a n :=
    fun n => (Q (n + 1)).parameter_lower n (by omega)
  have hrLower : ∀ n, modelHoleLowerBound n < r n :=
    fun n => (Q (n + 1)).radius_lower n (by omega)
  have haLimit : Tendsto a atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le modelHoleLowerBound_tendsto tendsto_const_nhds
      (fun n => (haLower n).le) (fun n => (ha n).2.le)
  have hrLimit : Tendsto r atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le modelHoleLowerBound_tendsto tendsto_const_nhds
      (fun n => (hrLower n).le) (fun n => (hr n).2.le)
  have hr0 : r 0 = 1 / 2 := (Q 1).radius_initial (by omega)
  refine ⟨a, r, F, ha, haStrict, haLimit, hr, hr0, hrStrict, hrLimit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (Q (n + 1)).injective n (by omega)
  · intro k m hkm
    have h := (Q (m + 1)).preimage k (by omega)
    rw [hparam k m hkm] at h
    exact h
  · intro k m l hkm hml
    exact ModelHolePrefix.holes_mono Q hQ hkm (by omega : m + 1 ≤ l + 1)
  · intro k m hkm
    have h := (Q (m + 1)).critical k (by omega)
    rw [hparam k m hkm] at h
    exact h
  · intro k m hkm
    exact (Q (m + 1)).zero k hkm
  · intro k m hkm
    exact (hQ (m + 1)).2.2.2.1 k hkm
  · intro m hm
    have he : m - 1 + 1 = m := by omega
    change (modelBlaschkeCritical ((Q (m + 1)).parameter m) : ℂ) ∉
      ((Q (m - 1 + 1)).holes m).support
    rw [he]
    exact (hQ m).2.2.2.2

end MCWDClassification
