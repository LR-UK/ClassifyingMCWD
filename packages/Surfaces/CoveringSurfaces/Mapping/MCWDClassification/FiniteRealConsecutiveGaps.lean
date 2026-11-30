module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Consecutive elements of a finite actual cut set bracket every unit
parameter, including 0 and 1. Extrema of filtered finite sets construct the
neighbours; no subdivision certificate is assumed. -/
theorem exists_consecutive_finite_real_gap_covering
    (T : Finset ℝ) (h0 : 0 ∈ T) (h1 : 1 ∈ T) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ a ∈ T, ∃ b ∈ T, a < b ∧ a ≤ t ∧ t ≤ b ∧
      ∀ c ∈ T, ¬ (a < c ∧ c < b) := by
  classical
  by_cases ht1 : t < 1
  · let L := T.filter (fun u => u ≤ t)
    let R := T.filter (fun u => t < u)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,ht.1⟩⟩
    have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,ht1⟩⟩
    let a := L.max' hL
    let b := R.min' hR
    have ha := Finset.mem_filter.mp (L.max'_mem hL)
    have hb := Finset.mem_filter.mp (R.min'_mem hR)
    refine ⟨a,ha.1,b,hb.1,ha.2.trans_lt hb.2,ha.2,hb.2.le,?_⟩
    intro c hc hbetween
    by_cases hct : c ≤ t
    · have hh : c ≤ a := L.le_max' c (Finset.mem_filter.mpr ⟨hc,hct⟩)
      exact (not_lt_of_ge hh) hbetween.1
    · have hh : b ≤ c := R.min'_le c (Finset.mem_filter.mpr ⟨hc,lt_of_not_ge hct⟩)
      exact (not_lt_of_ge hh) hbetween.2
  · have hteq : t = 1 := le_antisymm ht.2 (le_of_not_gt ht1)
    let L := T.filter (fun u => u < 1)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩⟩
    let a := L.max' hL
    have ha := Finset.mem_filter.mp (L.max'_mem hL)
    refine ⟨a,ha.1,1,h1,ha.2,by rw [hteq];exact ha.2.le,hteq.le,?_⟩
    intro c hc hbetween
    have hh : c ≤ a := L.le_max' c (Finset.mem_filter.mpr ⟨hc,hbetween.2⟩)
    exact (not_lt_of_ge hh) hbetween.1

/-- Distinct consecutive gaps of ONE finite cut set have disjoint open
interiors. This is ordinary order separation, before transporting actual
arcs through their injective parameters. -/
theorem consecutive_finite_real_gaps_disjoint
    (T : Finset ℝ) (a b c d : ℝ)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hgap : ∀ t ∈ T, ¬ (a < t ∧ t < b))
    (hgap' : ∀ t ∈ T, ¬ (c < t ∧ t < d)) (hne : (a,b) ≠ (c,d)) :
    Disjoint (Ioo a b) (Ioo c d) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hac : a = c := by
    apply le_antisymm
    · by_contra hh
      exact hgap' a ha ⟨lt_of_not_ge hh,hx.1.trans hy.2⟩
    · by_contra hh
      exact hgap c hc ⟨lt_of_not_ge hh,hy.1.trans hx.2⟩
  have hbd : b = d := by
    apply le_antisymm
    · by_contra hh
      exact hgap d hd ⟨hac ▸ hy.1.trans hy.2,lt_of_not_ge hh⟩
    · by_contra hh
      exact hgap' b hb ⟨hac ▸ hx.1.trans hx.2,lt_of_not_ge hh⟩
  exact hne (Prod.ext hac hbd)
end MCWDClassification
