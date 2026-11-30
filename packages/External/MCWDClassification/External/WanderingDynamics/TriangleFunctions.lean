module
public import MCWDClassification.External.WanderingDynamics.Triangles

@[expose] public section

open Set

namespace WanderingDynamics.FiniteTriangle

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

/-- The newest entry of a row, on that row's actual domain. -/
def currentMap (T : FiniteTriangle Φ k) (n : Fin k) :
    (T.neighborhood n).carrier → ℂ :=
  T.map n (Fin.last k) n.isLt

/-- An internal representative of the newest row entry. -/
noncomputable def currentEval (T : FiniteTriangle Φ k) (n : Fin k) : ℂ → ℂ :=
  FunctionTheory.domainExtension (T.currentMap n)

theorem analytic_currentEval (T : FiniteTriangle Φ k) (n : Fin k) :
    AnalyticOnNhd ℂ (T.currentEval n) (T.neighborhood n).carrier :=
  ((T.holomorphic n (Fin.last k) n.isLt).differentiableOn_extension
    (T.neighborhood n).isOpen).analyticOnNhd (T.neighborhood n).isOpen

theorem currentEval_marked (T : FiniteTriangle Φ k) (n : Fin k)
    {c : ℂ} (hc : c ∈ Φ.marks n) : T.currentEval n c = Φ.eval n c := by
  rw [currentEval, FunctionTheory.domainExtension_apply (T.currentMap n) c
    ((T.neighborhood n).contains_marks hc),
    Φ.eval_apply n c (Φ.compact_subset_domain n (Φ.marks_subset_compact n hc))]
  exact T.marked_value n (Fin.last k) n.isLt ⟨c, hc⟩

theorem currentEval_marked_degree (T : FiniteTriangle Φ k) (n : Fin k)
    {c : ℂ} (hc : c ∈ Φ.marks n) :
    analyticOrderAt (fun z => T.currentEval n z - T.currentEval n c) c =
      analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c := by
  exact T.marked_degree n (Fin.last k) n.isLt ⟨c, hc⟩

theorem mapsTo_currentEval_marks (T : FiniteTriangle Φ k) (n : Fin k) :
    MapsTo (T.currentEval n) (Φ.marks n) (Φ.marks (n + 1)) := by
  intro c hc
  rw [T.currentEval_marked n hc]
  exact Φ.mapsTo_eval_marks n hc

theorem currentEval_restrict (T : FiniteTriangle Φ k) {j : ℕ} (hj : j ≤ k)
    (n : Fin j) :
    (T.restrict j hj).currentEval n =
      FunctionTheory.domainExtension
        (T.map ⟨n, lt_of_lt_of_le n.isLt hj⟩ ⟨j, Nat.lt_succ_of_le hj⟩ n.isLt) := rfl

end WanderingDynamics.FiniteTriangle
