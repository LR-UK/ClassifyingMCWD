module
public import MCWDClassification.External.WanderingDynamics.TriangleState
public import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics.TriangleState

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

/-- Compose the preceding coordinates with the new corrections and append
the identity coordinate at the new terminal row. -/
noncomputable def correctedCoordinates (S : TriangleState T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ) : Fin (k + 2) → ℂ ≃ₜ ℂ :=
  Fin.lastCases (Homeomorph.refl ℂ) (fun n => (S.coordinate n).trans (E n))

theorem correctedCoordinates_castSucc (S : TriangleState T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ) (n : Fin (k + 1)) :
    S.correctedCoordinates E n.castSucc = (S.coordinate n).trans (E n) := by
  simp only [correctedCoordinates, Fin.lastCases_castSucc]

private theorem refl_function : (Homeomorph.refl ℂ : ℂ → ℂ) = id := by
  funext z
  rfl

private theorem trans_function (a b : ℂ ≃ₜ ℂ) :
    (a.trans b : ℂ → ℂ) = (b : ℂ → ℂ) ∘ (a : ℂ → ℂ) := by
  funext z
  exact Homeomorph.trans_apply a b z

private theorem trans_inverse_function (a b : ℂ ≃ₜ ℂ) :
    ((a.trans b).symm : ℂ → ℂ) = (a.symm : ℂ → ℂ) ∘ (b.symm : ℂ → ℂ) := by
  funext z
  exact Homeomorph.symm_trans_apply a b z

private theorem corrected_last_function (S : TriangleState T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ) :
    (S.correctedCoordinates E (Fin.last (k + 1)) : ℂ → ℂ) = id := by
  simp only [correctedCoordinates, Fin.lastCases_last, refl_function]

private theorem corrected_cast_function (S : TriangleState T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ) (n : Fin (k + 1)) :
    (S.correctedCoordinates E n.castSucc : ℂ → ℂ) =
      (E n : ℂ → ℂ) ∘ (S.coordinate n : ℂ → ℂ) := by
  rw [S.correctedCoordinates_castSucc E n, trans_function]

/-- Neighbourhood conjugacies of the correction maps extend the whole finite
triangle state. This also retains the analytic germs at boundary points. -/
noncomputable def extend (S : TriangleState T) (T' : FiniteTriangle Φ (k + 1))
    (hp : T'.restrict k (Nat.le_succ k) = T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ)
    (HE : ∀ n : Fin (k + 1),
      ContDiff ℝ ∞ (E n : ℂ → ℂ) ∧
      ContDiff ℝ ∞ ((E n).symm : ℂ → ℂ) ∧
      AnalyticOnNhd ℂ (E n : ℂ → ℂ) (S.coordinate n '' Φ.compactSet n) ∧
      (∀ a ∈ S.coordinate n '' Φ.compactSet n, deriv (E n : ℂ → ℂ) a ≠ 0) ∧
      (∀ c ∈ Φ.marks n, E n c = c) ∧
      ∀ z ∉ (T'.neighborhood n).carrier, E n z = z)
    (Hchain : ∀ n : Fin k, ∀ a ∈ S.coordinate n.castSucc '' Φ.compactSet n,
      (fun z => T'.currentEval n.castSucc (E n.castSucc z)) =ᶠ[𝓝 a]
        (fun z => E n.succ (T.currentEval n z)))
    (Hterminal : ∀ a ∈ Φ.compactSet k,
      (fun z => T'.currentEval (Fin.last k) (E (Fin.last k) z)) =ᶠ[𝓝 a] Φ.eval k) :
    TriangleState T' where
  coordinate := S.correctedCoordinates E
  smooth n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · rw [corrected_last_function]
      exact contDiff_id
    · rw [corrected_cast_function]
      exact (HE i).1.comp (S.smooth i)
  smooth_inverse n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · simp only [correctedCoordinates, Fin.lastCases_last, Homeomorph.refl_symm,
        refl_function]
      exact contDiff_id
    · rw [correctedCoordinates_castSucc, trans_inverse_function]
      exact (S.smooth_inverse i).comp (HE i).2.1
  terminal := by simp only [correctedCoordinates, Fin.lastCases_last]
  analytic n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · rw [corrected_last_function]
      exact analyticOnNhd_id
    · rw [corrected_cast_function]
      intro a ha
      exact ((HE i).2.2.1 (S.coordinate i a) ⟨a, ha, rfl⟩).comp (S.analytic i a ha)
  derivative_ne_zero n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · intro a ha
      rw [corrected_last_function]
      simp
    · intro a ha
      have hE := (HE i).2.2.1 (S.coordinate i a) ⟨a, ha, rfl⟩
      rw [corrected_cast_function,
        deriv_comp a hE.differentiableAt (S.analytic i a ha).differentiableAt]
      exact mul_ne_zero ((HE i).2.2.2.1 _ ⟨a, ha, rfl⟩) (S.derivative_ne_zero i a ha)
  fixes_marks n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · intro c hc
      exact congrFun (S.corrected_last_function E) c
    · intro c hc
      rw [show S.correctedCoordinates E i.castSucc c =
        E i (S.coordinate i c) from congrFun (S.corrected_cast_function E i) c,
        S.fixes_marks i c hc]
      exact (HE i).2.2.2.2.1 c hc
  identity_outside n z hz := by
    have HS : ∀ i : Fin (k + 1),
        z ∉ (T'.neighborhood i).carrier → S.coordinate i z = z := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro _
        rw [S.terminal]
        rfl
      · intro hz'
        have Hdom : (T'.neighborhood j.castSucc).carrier =
            (T.neighborhood j).carrier := by
          exact congrArg (fun A : FiniteTriangle Φ k =>
            (A.neighborhood j).carrier) hp
        exact S.identity_outside j z (by rwa [← Hdom])
    rw [show S.correctedCoordinates E n.castSucc z = E n (S.coordinate n z) from
      congrFun (S.corrected_cast_function E n) z, HS n hz]
    exact (HE n).2.2.2.2.2 z hz
  conjugacy n := by
    refine Fin.lastCases ?_ (fun i => ?_) n
    · intro a ha
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by
        apply Fin.ext
        rfl
      simp only [hsucc, corrected_cast_function, corrected_last_function,
        S.terminal, refl_function, Function.comp_def, id_eq, Fin.val_last]
      exact Hterminal a ha
    · intro a ha
      have hsucc : i.castSucc.succ = i.succ.castSucc := by
        apply Fin.ext
        rfl
      simp only [hsucc, corrected_cast_function, Function.comp_def, Fin.val_castSucc]
      have H := (S.coordinate i.castSucc).continuous.continuousAt.eventually
        (Hchain i (S.coordinate i.castSucc a) ⟨a, ha, rfl⟩)
      filter_upwards [H, S.conjugacy i a ha] with z hz hz'
      simpa only [hz'] using hz

theorem extend_coordinate_castSucc (S : TriangleState T)
    (T' : FiniteTriangle Φ (k + 1)) (hp : T'.restrict k (Nat.le_succ k) = T)
    (E : Fin (k + 1) → ℂ ≃ₜ ℂ) (HE Hchain Hterminal) (n : Fin (k + 1)) :
    (S.extend T' hp E HE Hchain Hterminal).coordinate n.castSucc =
      (S.coordinate n).trans (E n) := S.correctedCoordinates_castSucc E n

end WanderingDynamics.TriangleState
