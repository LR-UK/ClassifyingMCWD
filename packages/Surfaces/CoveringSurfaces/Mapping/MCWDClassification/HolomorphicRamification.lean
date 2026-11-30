module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace MCWDClassification

/-- Local multiplicity, retaining infinite order rather than replacing it
by a natural-number junk value. All nonconstant germs have finite order. -/
def localMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ∞ :=
  analyticOrderAt (fun w => f w - f z) z

/-- Critical-point multiplicity is the zero order of the derivative.
At a regular point this is zero. -/
def ramificationMultiplicity (f : ℂ → ℂ) (z : ℂ) : ℕ∞ :=
  analyticOrderAt (deriv f) z

/-- Mathlib's analytic order differentiation formula gives exactly the
local multiplicity/ramification relation needed by Riemann–Hurwitz. -/
theorem ramificationMultiplicity_add_one {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    ramificationMultiplicity f z + 1 = localMultiplicity f z :=
  hf.analyticOrderAt_deriv_add_one

theorem localMultiplicity_pos {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    0 < localMultiplicity f z := by
  rw [← ramificationMultiplicity_add_one hf]
  exact lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1)
    (le_add_of_nonneg_left bot_le)

theorem localMultiplicity_ne_top_of_not_locally_constant {f : ℂ → ℂ} {z : ℂ}
    (hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z) : localMultiplicity f z ≠ ⊤ := by
  intro h
  have he := analyticOrderAt_eq_top.mp h
  apply hnc
  filter_upwards [he] with w hw
  exact sub_eq_zero.mp hw

theorem ramificationMultiplicity_ne_top_of_not_locally_constant {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    ramificationMultiplicity f z ≠ ⊤ := by
  intro h
  have he := ramificationMultiplicity_add_one hf
  rw [h, top_add] at he
  exact localMultiplicity_ne_top_of_not_locally_constant hnc he.symm

@[simp] theorem ramificationMultiplicity_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    ramificationMultiplicity f z = 0 ↔ deriv f z ≠ 0 :=
  hf.deriv.analyticOrderAt_eq_zero

/-- Total critical multiplicity is the extended sum of its nonnegative
local values, defined as the supremum of finite partial sums. This keeps
infinite ramification visible without a finiteness hypothesis. -/
def totalRamification (f : ℂ → ℂ) (U : Set ℂ) : ℕ∞ :=
  ⨆ s : Finset U, ∑ z ∈ s, ramificationMultiplicity f z

theorem ramificationMultiplicity_le_total {f : ℂ → ℂ} {U : Set ℂ}
    {z : ℂ} (hz : z ∈ U) : ramificationMultiplicity f z ≤ totalRamification f U := by
  classical
  unfold totalRamification
  simpa only [Finset.sum_singleton] using
    (le_iSup (fun s : Finset U => ∑ a ∈ s, ramificationMultiplicity f a)
      ({⟨z, hz⟩} : Finset U))

/-- Vanishing of the actual extended total is equivalent to vanishing of
every local ramification multiplicity. -/
theorem totalRamification_eq_zero_iff {f : ℂ → ℂ} {U : Set ℂ} :
    totalRamification f U = 0 ↔ ∀ z ∈ U, ramificationMultiplicity f z = 0 := by
  constructor
  · intro h z hz
    exact le_antisymm (h ▸ ramificationMultiplicity_le_total hz) bot_le
  · intro h
    apply le_antisymm _ bot_le
    apply iSup_le
    intro s
    exact le_of_eq (Finset.sum_eq_zero (fun z _ => h z z.property))

theorem totalRamification_eq_zero_iff_deriv_ne_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    totalRamification f U = 0 ↔ ∀ z ∈ U, deriv f z ≠ 0 := by
  rw [totalRamification_eq_zero_iff]
  exact forall_congr' (fun z => forall_congr' (fun hz => ramificationMultiplicity_eq_zero (hf z hz)))

end MCWDClassification
