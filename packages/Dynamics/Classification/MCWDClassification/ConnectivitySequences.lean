module
public import Mathlib.Data.ENat.SuccOrder
public import Mathlib.Order.WellFounded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- The discrete numerical step from Bolsch's mapping alternatives to the
connectivity trichotomy cited as Lemma6.2 (update5,1643–1650). The analytic
mapping inequality is an explicit input here, not a proved meromorphic
statement: when the target has at least three complementary components,
its connectivity cannot exceed that of the source. -/
theorem connectivity_sequence_trichotomy (c : ℕ → ℕ∞)
    (hpos : ∀ n, 1 ≤ c n)
    (hstep : ∀ n, 3 ≤ c (n + 1) → c (n + 1) ≤ c n) :
    (∀ n, c n = ⊤) ∨
    (∃ k : ℕ, 3 ≤ k ∧ ∃ N : ℕ, ∀ n ≥ N, c n = (k : ℕ∞)) ∨
    (∃ N : ℕ, ∀ n ≥ N, c n = 1 ∨ c n = 2) := by
  obtain ⟨v, ⟨N, hN⟩, hmin⟩ := wellFounded_lt.has_min (range c) (range_nonempty c)
  have hv : ∀ n, v ≤ c n := fun n => le_of_not_gt (hmin _ (mem_range_self n))
  by_cases htop : v = ⊤
  · exact Or.inl (fun n => top_le_iff.mp (htop ▸ hv n))
  have hthree : ∀ a : ℕ∞, ¬ a ≤ 2 → 3 ≤ a := by
    intro a ha
    exact (by norm_num : (2 : ℕ∞) + 1 = 3) ▸
      ((ENat.add_one_le_iff (by norm_num : (2 : ℕ∞) ≠ ⊤)).mpr (lt_of_not_ge ha))
  by_cases hsmall : v ≤ 2
  · right; right
    have htail : ∀ n ≥ N, c n ≤ 2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hN ▸ hsmall
      | succ n hn ih =>
          by_contra h
          exact h ((hstep n (hthree _ h)).trans ih)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm, hm2⟩ := (ENat.le_natCast_iff (k := 2)).mp (htail n hn)
    have hm1 : 1 ≤ m := by exact_mod_cast hm ▸ hpos n
    have he : m = 1 ∨ m = 2 := by omega
    rcases he with rfl | rfl
    · exact Or.inl hm
    · exact Or.inr hm
  · right; left
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hkv : 3 ≤ v := hthree v hsmall
    have hk3 : 3 ≤ k := by exact_mod_cast hk ▸ hkv
    refine ⟨k, hk3, N, fun n hn => ?_⟩
    have hle : c n ≤ v := by
      induction n, hn using Nat.le_induction with
      | base => exact le_of_eq hN
      | succ n hn ih => exact (hstep n (hkv.trans (hv (n + 1)))).trans ih
    exact (le_antisymm hle (hv n)).trans hk.symm

/-- The finite-degree Riemann–Hurwitz numerical inequality in the range
where the target connectivity is at least three. All variables are finite
integers, so subtraction is interpreted in ℤ as in the source formula. -/
theorem connectivity_le_of_riemannHurwitz
    (u v degree ramification : ℕ) (hv : 3 ≤ v) (hd : 1 ≤ degree)
    (h : (u : ℤ) - 2 = (degree : ℤ) * ((v : ℤ) - 2) + ramification) : v ≤ u := by
  have hprod : (v : ℤ) - 2 ≤ (degree : ℤ) * ((v : ℤ) - 2) := by
    nlinarith
  omega

/--Source: source/MCWD.pdf.                   
                                                                       
                                                    -/
theorem degree_one_of_equal_connectivity_riemannHurwitz
    (k degree ramification : ℕ) (hk : 3 ≤ k) (hd : 1 ≤ degree)
    (h : (k : ℤ) - 2 = (degree : ℤ) * ((k : ℤ) - 2) + ramification) :
    degree = 1 ∧ ramification = 0 := by
  have hd1 : degree ≤ 1 := by nlinarith
  have he : degree = 1 := by omega
  subst degree
  constructor
  · rfl
  · omega

/-- In the doubly connected finite-degree branch the same formula has no
ramification. The covering-map conclusion still requires the analytic
proper-map and local-degree bridges and is not asserted by this lemma. -/
theorem ramification_zero_of_connectivity_two_riemannHurwitz
    (degree ramification : ℕ)
    (h : (2 : ℤ) - 2 = (degree : ℤ) * ((2 : ℤ) - 2) + ramification) :
    ramification = 0 := by
  omega

end MCWDClassification
