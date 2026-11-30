module
public import MCWDClassification.External.WanderingDynamics.GlobalApproximationStep
public import MCWDClassification.External.WanderingDynamics.RealisationGeometry
public import FunctionTheory.Topology.BoundaryBarriers

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- The finite history and the geometric facts retained by the induction. -/
structure RealisationLevel {Φ : MarkedHolomorphicSystem}
    (Γ : RealisationGeometry Φ) (k : ℕ) where
  history : GlobalFiniteTriangle Φ k
  compact_closure : ∀ n : Fin k, IsCompact (closure (history.neighborhood n).carrier)
  inside_working : ∀ n : Fin k, closure (history.neighborhood n).carrier ⊆ Γ.working n
  meromorphic : MeromorphicOn (history.function (Fin.last k)) univ

namespace RealisationLevel

variable {Φ : MarkedHolomorphicSystem} {Γ : RealisationGeometry Φ} {k : ℕ}

/-- Before the first row, the global approximant is the trapping constant. -/
def initial (Γ : RealisationGeometry Φ) : RealisationLevel Γ 0 where
  history := GlobalFiniteTriangle.empty Φ (fun _ => Γ.centre)
  compact_closure n := Fin.elim0 n
  inside_working n := Fin.elim0 n
  meromorphic := analyticOnNhd_const.meromorphicOn

/-- The complete finite successor step. Target sets are chosen after the
finite history fixes their tolerance and before the new approximation. -/
theorem exists_successor (L : RealisationLevel Γ k)
    (δ : FiniteTriangle Φ k → ModelNeighborhood Φ k → ℝ)
    (hδ : ∀ T U, 0 < δ T U)
    (η b : ℝ) (hη : 0 < η) (hb : 0 < b) :
    ∃ (L' : RealisationLevel Γ (k + 1)) (Q R : Set ℂ),
      L'.history.restrict k (Nat.le_succ k) = L.history ∧
      L'.history.toTriangle.ColumnClose
        (δ L.history.toTriangle (L'.history.neighborhood (Fin.last k))) ∧
      Q.Finite ∧ Q ⊆ Γ.working k \ Φ.compactSet k ∧
      frontier (Φ.compactSet k) ⊆ thickening η Q ∧
      IsCompact R ∧ Q ⊆ interior R ∧ R ⊆ Γ.working k ∧
      AnalyticOnNhd ℂ (L'.history.function (Fin.last (k + 1))) R ∧
      (∀ z ∈ R, ‖L'.history.function (Fin.last (k + 1)) z - Γ.centre‖ ≤ b) ∧
      AnalyticOnNhd ℂ (fun z => L.history.function (Fin.last k) z -
        L'.history.function (Fin.last (k + 1)) z) (Γ.exhaustion k) ∧
      ∀ z ∈ Γ.exhaustion k, ‖L.history.function (Fin.last k) z -
        L'.history.function (Fin.last (k + 1)) z‖ ≤ b := by
  obtain ⟨Q, R, U, hQ, hQsub, hcover, hR, hQR, hRsub, hU, hKU, hUc, hUW, hUR⟩ :=
    FunctionTheory.exists_boundary_barrier_neighborhood
      (Φ.isCompact k) (Γ.isOpen k) (Γ.contains k) hη
  let V : ModelNeighborhood Φ k := {
    carrier := U
    isOpen := hU
    contains_compact := hKU
    subset_domain := subset_closure.trans (hUW.trans
      (subset_closure.trans (Γ.closure_subset_domain k)))
  }
  have hVdom : closure V.carrier ⊆ Φ.domain k :=
    hUW.trans (subset_closure.trans (Γ.closure_subset_domain k))
  have hAV : Disjoint (Γ.exhaustion k) (closure V.carrier) :=
    (Γ.avoids_later k k le_rfl).mono_right (hUW.trans subset_closure)
  have hAR : Disjoint (Γ.exhaustion k) R :=
    (Γ.avoids_later k k le_rfl).mono_right
      (fun z hz => subset_closure (hRsub hz).1)
  have hOld : ∀ n : Fin k, (L.history.neighborhood n).carrier ⊆ Γ.exhaustion k := by
    intro n
    exact subset_closure.trans ((L.inside_working n).trans
      (subset_closure.trans (Γ.contains_earlier n k n.isLt)))
  obtain ⟨G, hprefix, hlast, hclose, hg, herr, hbound, hgR, htrap⟩ :=
    L.history.exists_close_extension V (Γ.exhaustion k) R Γ.centre
      (Γ.compact_exhaustion k) hR hUc hVdom hAV hAR hUR hOld L.meromorphic
      (δ L.history.toTriangle V) b (hδ _ _) hb
  have hprev : ∀ n : Fin k, G.neighborhood n.castSucc = L.history.neighborhood n := by
    intro n
    exact congrArg (fun H : GlobalFiniteTriangle Φ k => H.neighborhood n) hprefix
  let L' : RealisationLevel Γ (k + 1) := {
    history := G
    compact_closure := by
      intro n
      refine Fin.lastCases ?_ (fun i => ?_) n
      · rw [hlast]
        exact hUc
      · rw [hprev i]
        exact L.compact_closure i
    inside_working := by
      intro n
      refine Fin.lastCases ?_ (fun i => ?_) n
      · rw [hlast]
        exact hUW
      · rw [hprev i]
        exact L.inside_working i
    meromorphic := hg
  }
  refine ⟨L', Q, R, hprefix, ?_, hQ, hQsub, hcover, hR, hQR,
    (fun z hz => (hRsub hz).1), hgR, htrap, herr, hbound⟩
  change G.toTriangle.ColumnClose (δ L.history.toTriangle (G.neighborhood (Fin.last k)))
  rwa [hlast]

end RealisationLevel
end WanderingDynamics
