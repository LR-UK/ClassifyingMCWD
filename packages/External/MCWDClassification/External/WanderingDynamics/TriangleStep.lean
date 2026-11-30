module
public import MCWDClassification.External.WanderingDynamics.TriangleStepReference
public import MCWDClassification.External.WanderingDynamics.TriangleStateExtension

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

namespace FiniteTriangle

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

/-- Uniform closeness of the new column to the old one and to the new model row. -/
def ColumnClose (T' : FiniteTriangle Φ (k + 1)) (δ : ℝ) : Prop :=
  ∀ n : Fin (k + 1), ∀ z ∈ (T'.neighborhood n).carrier,
    ‖(T'.restrict k (Nat.le_succ k)).referenceMap n z - T'.currentEval n z‖ ≤ δ

theorem ColumnClose.mono {T' : FiniteTriangle Φ (k + 1)} {δ δ' : ℝ}
    (h : T'.ColumnClose δ) (hδ : δ ≤ δ') : T'.ColumnClose δ' :=
  fun n z hz => (h n z hz).trans hδ

theorem extendedDomain_of_extension (T : FiniteTriangle Φ k)
    (T' : FiniteTriangle Φ (k + 1)) (U : ModelNeighborhood Φ k)
    (hp : T'.restrict k (Nat.le_succ k) = T)
    (hu : T'.neighborhood (Fin.last k) = U)
    (n : Fin (k + 1)) :
    (T'.neighborhood n).carrier = T.extendedDomain U n := by
  by_cases hn : (n : ℕ) < k
  · have H := congrArg (fun A : FiniteTriangle Φ k =>
      (A.neighborhood ⟨n, hn⟩).carrier) hp
    simpa only [FiniteTriangle.restrict, FiniteTriangle.extendedDomain, dite_eq_left hn] using H
  · have heq : n = Fin.last k := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    subst n
    simp only [FiniteTriangle.extendedDomain, Fin.val_last,
      dite_eq_right (Nat.lt_irrefl k), hu]

end FiniteTriangle

namespace TriangleState

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

/-- The concrete induction step: a positive tolerance is chosen from the
existing state and the new row domain, before the new column is supplied. -/
theorem exists_next_state (S : TriangleState T) (U : ModelNeighborhood Φ k)
    (m : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ n ≤ k, 0 < ε n) :
    ∃ δ > 0, ∀ T' : FiniteTriangle Φ (k + 1),
      T'.restrict k (Nat.le_succ k) = T →
      T'.neighborhood (Fin.last k) = U →
      T'.ColumnClose δ →
      ∃ S' : TriangleState T',
        ∀ n : Fin (k + 1),
          FunctionTheory.finiteSmoothNormOn (m n)
            (fun z => S'.coordinate n.castSucc z - S.coordinate n z) univ <
              ENNReal.ofReal (ε n) := by
  classical
  obtain ⟨δ, hδ, Hδ⟩ := S.exists_step_corrections U m ε hε
  refine ⟨δ, hδ, ?_⟩
  intro T' hp hu hc
  let f : ℕ → ℂ → ℂ := fun n =>
    if hn : n ≤ k then T'.currentEval ⟨n, Nat.lt_succ_of_le hn⟩ else Φ.eval n
  have Hdom := T.extendedDomain_of_extension T' U hp hu
  have Hf : ∀ n : Fin (k + 1), f n = T'.currentEval n := by
    intro n
    simp only [f, dite_eq_left (Nat.le_of_lt_succ n.isLt)]
  have Hanalytic : ∀ n ≤ k, AnalyticOnNhd ℂ (f n) (T.extendedDomain U n) := by
    intro n hn
    have H := T'.analytic_currentEval ⟨n, Nat.lt_succ_of_le hn⟩
    rw [Hdom ⟨n, Nat.lt_succ_of_le hn⟩] at H
    simpa only [f, dite_eq_left hn] using H
  have Hvalue : ∀ n ≤ k, ∀ c ∈ Φ.marks n, f n c = T.referenceMap n c := by
    intro n hn c hc
    rw [T.referenceMap_marked n hc]
    simpa only [f, dite_eq_left hn] using
      T'.currentEval_marked ⟨n, Nat.lt_succ_of_le hn⟩ hc
  have Horder : ∀ n ≤ k, ∀ c ∈ Φ.marks n,
      analyticOrderAt (fun z => T.referenceMap n z - T.referenceMap n c) c ≤
        analyticOrderAt (fun z => f n z - f n c) c := by
    intro n hn c hc
    rw [T.referenceMap_marked_degree n hc]
    simpa only [f, dite_eq_left hn] using
      (T'.currentEval_marked_degree ⟨n, Nat.lt_succ_of_le hn⟩ hc).symm.le
  have Hclose : ∀ n ≤ k, ∀ z ∈ T.extendedDomain U n,
      ‖T.referenceMap n z - f n z‖ ≤ δ := by
    intro n hn z hz
    have hz' : z ∈ (T'.neighborhood ⟨n, Nat.lt_succ_of_le hn⟩).carrier := by
      rwa [Hdom ⟨n, Nat.lt_succ_of_le hn⟩]
    have H := hc ⟨n, Nat.lt_succ_of_le hn⟩ z hz'
    change ‖(T'.restrict k (Nat.le_succ k)).referenceMap n z -
      T'.currentEval ⟨n, Nat.lt_succ_of_le hn⟩ z‖ ≤ δ at H
    rw [hp] at H
    simpa only [f, dite_eq_left hn] using H
  obtain ⟨E, HE, Hchain, Hterminal⟩ := Hδ f Hanalytic Hvalue Horder Hclose
  let E' : Fin (k + 1) → ℂ ≃ₜ ℂ := fun n => E n
  have HEs : ∀ n : Fin (k + 1),
      ContDiff ℝ ∞ (E' n : ℂ → ℂ) ∧
      ContDiff ℝ ∞ ((E' n).symm : ℂ → ℂ) ∧
      AnalyticOnNhd ℂ (E' n : ℂ → ℂ) (S.coordinate n '' Φ.compactSet n) ∧
      (∀ a ∈ S.coordinate n '' Φ.compactSet n, deriv (E' n : ℂ → ℂ) a ≠ 0) ∧
      (∀ c ∈ Φ.marks n, E' n c = c) ∧
      ∀ z ∉ (T'.neighborhood n).carrier, E' n z = z := by
    intro n
    have H := HE n (Nat.le_of_lt_succ n.isLt)
    rw [S.coordinateAt_eq n] at H
    refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, ?_⟩
    intro z hz
    exact H.2.2.2.2.2.1 z (by rwa [← Hdom n])
  have HC : ∀ n : Fin k, ∀ a ∈ S.coordinate n.castSucc '' Φ.compactSet n,
      (fun z => T'.currentEval n.castSucc (E' n.castSucc z)) =ᶠ[𝓝 a]
        (fun z => E' n.succ (T.currentEval n z)) := by
    intro n
    have H := Hchain n n.isLt
    rw [S.coordinateAt_castSucc n] at H
    have Hfn : f (n : ℕ) = T'.currentEval n.castSucc := by
      simpa only [Fin.val_castSucc] using Hf n.castSucc
    simpa only [Hfn, FiniteTriangle.referenceMap, dite_eq_left n.isLt,
      E', Fin.val_castSucc, Fin.val_succ] using H
  have HT : ∀ a ∈ Φ.compactSet k,
      (fun z => T'.currentEval (Fin.last k) (E' (Fin.last k) z)) =ᶠ[𝓝 a] Φ.eval k := by
    have Hfk : f k = T'.currentEval (Fin.last k) := by
      simpa only [Fin.val_last] using Hf (Fin.last k)
    simpa only [S.coordinateAt_terminal, Homeomorph.refl_apply, image_id,
      Hfk, FiniteTriangle.referenceMap, dite_eq_right (Nat.lt_irrefl k),
      E', Fin.val_last] using Hterminal
  let S' := S.extend T' hp E' HEs HC HT
  refine ⟨S', ?_⟩
  intro n
  have H := (HE n (Nat.le_of_lt_succ n.isLt)).2.2.2.2.2.2.2.2
  rw [S.coordinateAt_eq n] at H
  have Hfun : (fun z => S'.coordinate n.castSucc z - S.coordinate n z) =
      (fun z => E n (S.coordinate n z) - S.coordinate n z) := by
    funext z
    rw [show S'.coordinate n.castSucc = (S.coordinate n).trans (E' n) from
      S.extend_coordinate_castSucc T' hp E' HEs HC HT n]
    rfl
  rw [Hfun]
  exact H

end TriangleState
end WanderingDynamics
