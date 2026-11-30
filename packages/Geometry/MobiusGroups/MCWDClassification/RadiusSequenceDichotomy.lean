module
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Monotone.Basic

@[expose] public section
open Set Filter
open scoped Topology ENNReal
namespace MCWDClassification

/-- The numerical trapping argument in Lemma 4.3, original lines 779--782:
if every bounded region eventually forces a decrease, the sequence either
escapes to infinity or is eventually finite and nonincreasing. -/
theorem radius_sequence_dichotomy (r : ℕ → ℝ≥0∞)
    (h : ∀ b : ℕ, ∀ᶠ n in atTop, r n ≤ b → r (n + 1) ≤ r n) :
    Tendsto r atTop (𝓝 ⊤) ∨
      ∃ N : ℕ, (∀ n ≥ N, r n < ⊤) ∧ ∀ m ≥ N, ∀ n ≥ m, r n ≤ r m := by
  by_cases ht : Tendsto r atTop (𝓝 ⊤)
  · exact Or.inl ht
  right
  have hb : ∃ b : ℕ, ¬ ∀ᶠ n in atTop, (b : ℝ≥0∞) < r n := by
    by_contra hno
    push Not at hno
    exact ht (ENNReal.tendsto_nhds_top_iff_nat.2 hno)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h b)
  have hf : ∃ᶠ n in atTop, r n ≤ b := by
    simpa only [not_lt] using not_eventually.1 hb
  obtain ⟨N, hN, hNK⟩ := (hf.and_eventually (eventually_ge_atTop K)).exists
  have hbound : ∀ n ≥ N, r n ≤ b := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hN
    | succ n hn ih => exact (hK n (hNK.trans hn) ih).trans ih
  have hdec : ∀ n ≥ N, r (n + 1) ≤ r n :=
    fun n hn => hK n (hNK.trans hn) (hbound n hn)
  refine ⟨N, fun n hn => (hbound n hn).trans_lt (by simp), ?_⟩
  intro m hm n hmn
  exact antitoneOn_nat_Ici_of_succ_le hdec hm (hm.trans hmn) hmn

end MCWDClassification
