module
public import MCWDClassification.External.WanderingDynamics.TriangleStepReference

@[expose] public section

open Set

namespace WanderingDynamics.FiniteTriangle

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

/-- Natural indexing of finite row domains. Unused indices have domain univ;
all mathematical uses below are restricted to n<k. -/
def rowDomainAt (T : FiniteTriangle Φ k) (n : ℕ) : Set ℂ :=
  if hn : n < k then (T.neighborhood ⟨n, hn⟩).carrier else univ

theorem rowDomainAt_fin (T : FiniteTriangle Φ k) (n : Fin k) :
    T.rowDomainAt n = (T.neighborhood n).carrier := by
  simp only [rowDomainAt, dite_eq_left n.isLt]

theorem isOpen_rowDomainAt (T : FiniteTriangle Φ k) (n : ℕ) :
    IsOpen (T.rowDomainAt n) := by
  by_cases hn : n < k
  · simpa only [rowDomainAt, dite_eq_left hn] using (T.neighborhood ⟨n, hn⟩).isOpen
  · simpa only [rowDomainAt, dite_eq_right hn] using (isOpen_univ : IsOpen (univ : Set ℂ))

theorem referenceMap_fin (T : FiniteTriangle Φ k) (n : Fin k) :
    T.referenceMap n = T.currentEval n := by
  simp only [referenceMap, dite_eq_left n.isLt]

theorem analytic_referenceMap (T : FiniteTriangle Φ k) (n : ℕ) (hn : n < k) :
    AnalyticOnNhd ℂ (T.referenceMap n) (T.rowDomainAt n) := by
  simpa only [referenceMap, rowDomainAt, dite_eq_left hn] using T.analytic_currentEval ⟨n, hn⟩

end WanderingDynamics.FiniteTriangle
