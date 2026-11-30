module
public import MCWDClassification.External.WanderingDynamics.GlobalFiniteTriangle

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Successive compatible finite histories agree at every earlier level. -/
theorem global_history_consistency
    {Φ : MarkedHolomorphicSystem} (H : ∀ k, GlobalFiniteTriangle Φ k)
    (hstep : ∀ k, (H (k + 1)).restrict k (Nat.le_succ k) = H k) :
    ∀ j k (hjk : j ≤ k), (H k).restrict j hjk = H j := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact (H j).restrict_refl
  | succ k hjk ih =>
    rw [← GlobalFiniteTriangle.restrict_restrict (H (k + 1)) (Nat.le_succ k) hjk,
      hstep k, ih]

/-- The global functions and row domains can be read from their first
available levels; later finite histories retain exactly these data. -/
theorem exists_global_history_data
    {Φ : MarkedHolomorphicSystem} (H : ∀ k, GlobalFiniteTriangle Φ k)
    (hstep : ∀ k, (H (k + 1)).restrict k (Nat.le_succ k) = H k) :
    ∃ (U : ∀ n, ModelNeighborhood Φ n) (F : ℕ → ℂ → ℂ),
      (∀ k (n : Fin k), (H k).neighborhood n = U n) ∧
      (∀ k (j : Fin (k + 1)), (H k).function j = F j) ∧
      (∀ n j, n < j → AnalyticOnNhd ℂ (F j) (U n).carrier) ∧
      (∀ n j, n < j → ∀ c ∈ Φ.marks n, F j c = Φ.eval n c) ∧
      ∀ n j, n < j → ∀ c ∈ Φ.marks n,
        analyticOrderAt (fun z => F j z - F j c) c =
          analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c := by
  let U : ∀ n, ModelNeighborhood Φ n := fun n => (H (n + 1)).neighborhood (Fin.last n)
  let F : ℕ → ℂ → ℂ := fun j => (H j).function (Fin.last j)
  have hc := global_history_consistency H hstep
  have hU : ∀ k (n : Fin k), (H k).neighborhood n = U n := by
    intro k n
    exact congrArg (fun G : GlobalFiniteTriangle Φ (n + 1) =>
      G.neighborhood (Fin.last n)) (hc (n + 1) k (by omega))
  have hF : ∀ k (j : Fin (k + 1)), (H k).function j = F j := by
    intro k j
    exact congrArg (fun G : GlobalFiniteTriangle Φ j => G.function (Fin.last j))
      (hc j k (by omega))
  refine ⟨U, F, hU, hF, ?_, ?_, ?_⟩
  · intro n j hnj
    have he := (H j).holomorphic ⟨n, hnj⟩ (Fin.last j) hnj
    rw [hU j ⟨n, hnj⟩, hF j (Fin.last j)] at he
    exact he
  · intro n j hnj c hc
    have he := (H j).marked_value ⟨n, hnj⟩ (Fin.last j) hnj c hc
    rw [hF j (Fin.last j)] at he
    exact he
  · intro n j hnj c hc
    have he := (H j).marked_degree ⟨n, hnj⟩ (Fin.last j) hnj c hc
    rw [hF j (Fin.last j)] at he
    exact he

/-- Compatible finite histories determine a single infinite triangle whose
columns are restrictions of single global functions. Every finite part is
exactly the original finite history, so adaptive tolerances are unchanged. -/
theorem exists_infinite_triangle_of_global_histories
    {Φ : MarkedHolomorphicSystem} (H : ∀ k, GlobalFiniteTriangle Φ k)
    (hstep : ∀ k, (H (k + 1)).restrict k (Nat.le_succ k) = H k) :
    ∃ (T : InfiniteTriangle Φ) (F : ℕ → ℂ → ℂ),
      (∀ k, T.finitePart k = (H k).toTriangle) ∧
      (∀ k (j : Fin (k + 1)), (H k).function j = F j) ∧
      ∀ n j (hnj : n < j) (z : (T.neighborhood n).carrier),
        T.map n j hnj z = F j z := by
  obtain ⟨U, F, hU, hF, ha, hv, hd⟩ := exists_global_history_data H hstep
  let G : ∀ k, GlobalFiniteTriangle Φ k := fun k => {
    neighborhood := fun n => U n
    function := fun j => F j
    holomorphic := fun n j hnj => ha n j hnj
    marked_value := fun n j hnj => hv n j hnj
    marked_degree := fun n j hnj => hd n j hnj
  }
  have hG : ∀ k, G k = H k := by
    intro k
    apply GlobalFiniteTriangle.ext
    · exact funext (fun n => (hU k n).symm)
    · exact funext (fun j => (hF k j).symm)
  let T : InfiniteTriangle Φ := {
    neighborhood := U
    map := fun n j _ z => F j z
    holomorphic := fun n j hnj =>
      (G j).toTriangle.holomorphic ⟨n, hnj⟩ (Fin.last j) hnj
    marked_value := fun n j hnj c =>
      (G j).toTriangle.marked_value ⟨n, hnj⟩ (Fin.last j) hnj c
    marked_degree := fun n j hnj c =>
      (G j).toTriangle.marked_degree ⟨n, hnj⟩ (Fin.last j) hnj c
  }
  refine ⟨T, F, ?_, hF, fun _ _ _ _ => rfl⟩
  intro k
  change (G k).toTriangle = (H k).toTriangle
  rw [hG k]

end WanderingDynamics
