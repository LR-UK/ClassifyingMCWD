module
public import MCWDClassification.ProperHolomorphicSeededConnectivityRH

@[expose] public section
namespace MCWDClassification

/-- Numerical bounds from the signed-integer connectivity RH identity.
The convention c-2 is kept in integers, including c=1. -/
theorem connectivity_RH_count_bounds {d r u v : ℕ} (hd : 0 < d)
    (hr : r ≤ 2 * d - 2)
    (hRH : (u : ℤ) - 2 = (d : ℤ) * ((v : ℤ) - 2) + (r : ℤ)) :
    u ≤ d * v ∧ v ≤ u + 2 * d := by
  have hb : r + 2 ≤ 2 * d := by omega
  have hbI : (r : ℤ) + 2 ≤ 2 * (d : ℤ) := by exact_mod_cast hb
  have hdI : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have huI : (u : ℤ) ≤ (d : ℤ) * v := by nlinarith
  have hvI : (v : ℤ) ≤ (u : ℤ) + 2 * d := by
    have hprod : (0 : ℤ) ≤ ((d : ℤ) - 1) * (v : ℤ) := mul_nonneg (by omega) (by positivity)
    nlinarith
  exact ⟨by exact_mod_cast huI, by exact_mod_cast hvI⟩

end MCWDClassification
