module
public import MCWDClassification.FiniteNamedSignedLayerBudget
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- Canonical multiplicity layers above ANY valid finite valence bound
are empty. Different analytic constructions need not choose the same
bound; this is the actual source of cutoff independence. -/
theorem canonical_multiplicity_layer_empty_above_bound
    {X : Type*} (m : X → ℕ∞) (N : ℕ) (hN : ∀ x,m x ≤ (N : ℕ∞))
    (Ω : Set X) (k : ℕ) (hk : N ≤ k) :
    Ω ∩ {x | (k+1 : ℕ∞) ≤ m x} = ∅ := by
  ext x
  constructor
  · intro hx
    have hcast : (N : ℕ∞) < (k+1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hk
    exact False.elim ((not_le_of_gt hcast) (hx.2.trans (hN x)))
  · simp

/-- Reuse an ORIGINAL finite canonical bank budget through any cutoff,
without identifying existential valence witnesses. Membership is impossible
above the original bound. Literal clipping at the requested cutoff and
finite min-range identities preserve every named label and weight. -/
theorem finite_selected_budget_any_cutoff
    {A : Type*} (P : ℕ → A → Prop) (N : ℕ) (w : A → ℝ≥0∞) (B : ℝ≥0∞)
    (hAbove : ∀ k,N ≤ k → ∀ z,¬ P k z)
    (hBudget : ∀ S : ℕ → Finset A,
      (∀ k ∈ Finset.range N,∀ z ∈ S k,P k z) →
      (∑ k ∈ Finset.range N,∑ z ∈ S k,w z) ≤ B) :
    ∀ (M : ℕ) (S : ℕ → Finset A),
      (∀ k ∈ Finset.range M,∀ z ∈ S k,P k z) →
      (∑ k ∈ Finset.range M,∑ z ∈ S k,w z) ≤ B := by
  classical
  intro M S hS
  let cut := fun k => if k < M then S k else ∅
  have hCut (k : ℕ) (_hk : k ∈ Finset.range N) (z : A) (hz : z ∈ cut k) : P k z := by
    by_cases hkM : k < M
    · have hzS : z ∈ S k := by simpa only [cut,ite_eq_left hkM] using hz
      exact hS k (Finset.mem_range.mpr hkM) z hzS
    · have hzEmpty : z ∈ (∅ : Finset A) := by simpa only [cut,ite_eq_right hkM] using hz
      exact False.elim (Finset.notMem_empty z hzEmpty)
  have hZero (k : ℕ) (hkM : k < M) (hkN : N ≤ k) : S k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hAbove k hkN z (hS k (Finset.mem_range.mpr hkM) z hz)
  have hLeft : (∑ k ∈ Finset.range (min N M),∑ z ∈ S k,w z) =
      ∑ k ∈ Finset.range M,∑ z ∈ S k,w z := by
    apply Finset.sum_subset (Finset.range_mono (min_le_right N M))
    intro k hk hknot
    have hkM : k < M := Finset.mem_range.mp hk
    have hkN : N ≤ k := by
      have hmin : ¬ k < min N M := fun h => hknot (Finset.mem_range.mpr h)
      omega
    rw [hZero k hkM hkN]
    simp
  have hRight : (∑ k ∈ Finset.range (min N M),∑ z ∈ cut k,w z) =
      ∑ k ∈ Finset.range N,∑ z ∈ cut k,w z := by
    apply Finset.sum_subset (Finset.range_mono (min_le_left N M))
    intro k hk hknot
    have hkN : k < N := Finset.mem_range.mp hk
    have hkM : ¬ k < M := by
      intro h
      exact hknot (Finset.mem_range.mpr (lt_min hkN h))
    simp only [cut,ite_eq_right hkM,Finset.sum_empty]
  have hMiddle : (∑ k ∈ Finset.range (min N M),∑ z ∈ S k,w z) =
      ∑ k ∈ Finset.range (min N M),∑ z ∈ cut k,w z := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkM : k < M := lt_of_lt_of_le (Finset.mem_range.mp hk) (min_le_right N M)
    simp only [cut,ite_eq_left hkM]
  exact (hLeft.symm.trans (hMiddle.trans hRight)).trans_le (hBudget cut hCut)
end MCWDClassification
