module
public import MCWDClassification.External.WanderingDynamics.RealisationLevel
public import MCWDClassification.External.WanderingDynamics.GlobalHistory

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- The recursive Runge construction produces a single infinite triangle of
global meromorphic approximants. It simultaneously obeys the adaptive column
tolerances, all exhaustion error budgets, and all boundary-barrier targets. -/
theorem exists_global_approximating_triangle
    (Φ : MarkedHolomorphicSystem) (Γ : RealisationGeometry Φ)
    (δ : (k : ℕ) → FiniteTriangle Φ k → ModelNeighborhood Φ k → ℝ)
    (η : (k : ℕ) → FiniteTriangle Φ k → ℝ)
    (hδ : ∀ k T U, 0 < δ k T U) (hη : ∀ k T, 0 < η k T)
    (b : ℕ → ℝ) (hb : ∀ k, 0 < b k) :
    ∃ (T : InfiniteTriangle Φ) (F : ℕ → ℂ → ℂ) (Q R : ℕ → Set ℂ),
      F 0 = (fun _ => Γ.centre) ∧
      (∀ k, MeromorphicOn (F k) univ) ∧
      (∀ n, IsCompact (closure (T.neighborhood n).carrier) ∧
        closure (T.neighborhood n).carrier ⊆ Γ.working n) ∧
      (∀ k, (T.finitePart (k + 1)).ColumnClose
        (δ k (T.finitePart k) (T.neighborhood k))) ∧
      (∀ n j (hnj : n < j) (z : (T.neighborhood n).carrier), T.map n j hnj z = F j z) ∧
      (∀ k, AnalyticOnNhd ℂ (fun z => F (k + 1) z - F k z) (Γ.exhaustion k)) ∧
      (∀ k z, z ∈ Γ.exhaustion k → ‖F (k + 1) z - F k z‖ ≤ b k) ∧
      ∀ k,
        (Q k).Finite ∧ Q k ⊆ Γ.working k \ Φ.compactSet k ∧
        frontier (Φ.compactSet k) ⊆ thickening (η k (T.finitePart k)) (Q k) ∧
        IsCompact (R k) ∧ Q k ⊆ interior (R k) ∧ R k ⊆ Γ.working k ∧
        AnalyticOnNhd ℂ (F (k + 1)) (R k) ∧
        ∀ z ∈ R k, ‖F (k + 1) z - Γ.centre‖ ≤ b k := by
  classical
  have Hstep : ∀ k (L : RealisationLevel Γ k),
      ∃ (L' : RealisationLevel Γ (k + 1)) (Q R : Set ℂ),
        L'.history.restrict k (Nat.le_succ k) = L.history ∧
        L'.history.toTriangle.ColumnClose
          (δ k L.history.toTriangle (L'.history.neighborhood (Fin.last k))) ∧
        Q.Finite ∧ Q ⊆ Γ.working k \ Φ.compactSet k ∧
        frontier (Φ.compactSet k) ⊆ thickening (η k L.history.toTriangle) Q ∧
        IsCompact R ∧ Q ⊆ interior R ∧ R ⊆ Γ.working k ∧
        AnalyticOnNhd ℂ (L'.history.function (Fin.last (k + 1))) R ∧
        (∀ z ∈ R, ‖L'.history.function (Fin.last (k + 1)) z - Γ.centre‖ ≤ b k) ∧
        AnalyticOnNhd ℂ (fun z => L.history.function (Fin.last k) z -
          L'.history.function (Fin.last (k + 1)) z) (Γ.exhaustion k) ∧
        ∀ z ∈ Γ.exhaustion k, ‖L.history.function (Fin.last k) z -
          L'.history.function (Fin.last (k + 1)) z‖ ≤ b k :=
    fun k L => L.exists_successor (δ k) (hδ k) (η k L.history.toTriangle)
      (b k) (hη k _) (hb k)
  choose next targets barriers hprefix hclose hQfin hQsub hcover hRcomp hQR hRW hreg htrap
    herr hbound using Hstep
  let L : ∀ k, RealisationLevel Γ k :=
    Nat.rec (motive := fun k => RealisationLevel Γ k) (RealisationLevel.initial Γ) next
  have hLsucc : ∀ k, L (k + 1) = next k (L k) := fun _ => rfl
  have hp : ∀ k, (L (k + 1)).history.restrict k (Nat.le_succ k) = (L k).history :=
    fun k => hprefix k (L k)
  obtain ⟨T, F, hT, hF, hmap⟩ := exists_infinite_triangle_of_global_histories
    (fun k => (L k).history) hp
  have hlatest : ∀ k, (L k).history.function (Fin.last k) = F k := fun k =>
    hF k (Fin.last k)
  have hU : ∀ k, T.neighborhood k = (L (k + 1)).history.neighborhood (Fin.last k) := by
    intro k
    exact congrArg (fun S : FiniteTriangle Φ (k + 1) => S.neighborhood (Fin.last k)) (hT (k + 1))
  have hnextF : ∀ k, (next k (L k)).history.function (Fin.last (k + 1)) = F (k + 1) :=
    fun k => hlatest (k + 1)
  refine ⟨T, F, (fun k => targets k (L k)), (fun k => barriers k (L k)),
    ?_, ?_, ?_, ?_, hmap, ?_, ?_, ?_⟩
  · exact (hlatest 0).symm
  · intro k
    rw [← hlatest k]
    exact (L k).meromorphic
  · intro k
    rw [hU k]
    exact ⟨(L (k + 1)).compact_closure (Fin.last k),
      (L (k + 1)).inside_working (Fin.last k)⟩
  · intro k
    rw [hT (k + 1), hT k, hU k]
    exact hclose k (L k)
  · intro k
    have H := (herr k (L k)).neg
    change AnalyticOnNhd ℂ
      (fun z => -( (L k).history.function (Fin.last k) z -
        (next k (L k)).history.function (Fin.last (k + 1)) z)) (Γ.exhaustion k) at H
    simpa only [neg_sub, hlatest k, hnextF k] using H
  · intro k z hz
    have H := hbound k (L k) z hz
    rw [hlatest k, hnextF k, norm_sub_rev] at H
    exact H
  · intro k
    refine ⟨hQfin k (L k), hQsub k (L k), ?_, hRcomp k (L k),
      hQR k (L k), hRW k (L k), ?_, ?_⟩
    · rw [hT k]
      exact hcover k (L k)
    · rw [← hnextF k]
      exact hreg k (L k)
    · intro z hz
      rw [← hnextF k]
      exact htrap k (L k) z hz

end WanderingDynamics
