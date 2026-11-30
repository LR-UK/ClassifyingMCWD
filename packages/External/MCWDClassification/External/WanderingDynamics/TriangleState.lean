module
public import MCWDClassification.External.WanderingDynamics.TriangleFunctions
public import FunctionTheory.Conformal.LocalConjugacyCritical

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- A finite conjugacy state. The terminal coordinate is the identity.
Neighbourhood conjugacies retain critical-point information at all compact
points, including boundary points and isolated points. -/
structure TriangleState {Φ : MarkedHolomorphicSystem} {k : ℕ}
    (T : FiniteTriangle Φ k) where
  coordinate : Fin (k + 1) → ℂ ≃ₜ ℂ
  smooth : ∀ n : Fin (k + 1), ContDiff ℝ ∞ (coordinate n : ℂ → ℂ)
  smooth_inverse : ∀ n : Fin (k + 1), ContDiff ℝ ∞ ((coordinate n).symm : ℂ → ℂ)
  terminal : coordinate (Fin.last k) = Homeomorph.refl ℂ
  analytic : ∀ n : Fin (k + 1), AnalyticOnNhd ℂ (coordinate n : ℂ → ℂ) (Φ.compactSet n)
  derivative_ne_zero : ∀ n : Fin (k + 1), ∀ a ∈ Φ.compactSet n, deriv (coordinate n : ℂ → ℂ) a ≠ 0
  fixes_marks : ∀ n : Fin (k + 1), ∀ c ∈ Φ.marks n, coordinate n c = c
  identity_outside : ∀ n : Fin k, ∀ z ∉ (T.neighborhood n).carrier,
    coordinate n.castSucc z = z
  conjugacy : ∀ n : Fin k, ∀ a ∈ Φ.compactSet n,
    (fun z => T.currentEval n (coordinate n.castSucc z)) =ᶠ[𝓝 a]
      (fun z => coordinate n.succ (Φ.eval n z))

namespace TriangleState

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

/-- Fixing the complement and global injectivity keep the working domain invariant. -/
theorem mapsTo_domain (S : TriangleState T) (n : Fin k) :
    MapsTo (S.coordinate n.castSucc) (T.neighborhood n).carrier (T.neighborhood n).carrier := by
  intro z hz
  by_contra H
  have He := S.identity_outside n (S.coordinate n.castSucc z) H
  have hval : S.coordinate n.castSucc z = z := (S.coordinate n.castSucc).injective He
  rw [hval] at H
  exact H hz

theorem current_image_subset_domain (S : TriangleState T) (n : Fin k) :
    S.coordinate n.castSucc '' Φ.compactSet n ⊆ (T.neighborhood n).carrier := by
  rintro z ⟨a, ha, rfl⟩
  exact S.mapsTo_domain n ((T.neighborhood n).contains_compact ha)

theorem marks_subset_current_image (S : TriangleState T) (n : Fin k) :
    Φ.marks n ⊆ S.coordinate n.castSucc '' Φ.compactSet n := by
  intro c hc
  exact ⟨c, Φ.marks_subset_compact n hc, S.fixes_marks n.castSucc c hc⟩

theorem mapsTo_current_images (S : TriangleState T) (n : Fin k) :
    MapsTo (T.currentEval n) (S.coordinate n.castSucc '' Φ.compactSet n)
      (S.coordinate n.succ '' Φ.compactSet (n + 1)) := by
  rintro z ⟨a, ha, rfl⟩
  exact ⟨Φ.eval n a, Φ.mapsTo_eval_compact n ha, (S.conjugacy n a ha).eq_of_nhds.symm⟩

theorem locally_nonconstant_current (S : TriangleState T) (n : Fin k) :
    ∀ a ∈ S.coordinate n.castSucc '' Φ.compactSet n,
      ¬ ∀ᶠ z in 𝓝 a, T.currentEval n z = T.currentEval n a := by
  rintro z ⟨a, ha, rfl⟩
  exact FunctionTheory.locally_nonconstant_of_local_conjugacy
    (Φ.analytic_eval n a (Φ.compact_subset_domain n ha))
    (S.coordinate n.castSucc).continuous.continuousAt
    (S.analytic n.succ (Φ.eval n a) (Φ.mapsTo_eval_compact n ha))
    (S.derivative_ne_zero n.succ (Φ.eval n a) (Φ.mapsTo_eval_compact n ha))
    (Φ.locally_nonconstant_eval n a (Φ.compact_subset_domain n ha))
    (S.conjugacy n a ha)

theorem critical_control_current (S : TriangleState T) (n : Fin k) :
    ∀ z ∈ S.coordinate n.castSucc '' Φ.compactSet n,
      deriv (T.currentEval n) z = 0 → z ∈ Φ.marks n := by
  apply FunctionTheory.critical_control_on_image_of_local_conjugacy
    (f := Φ.eval n) (α := S.coordinate n.castSucc) (β := S.coordinate n.succ)
  · intro a ha
    exact (Φ.analytic_eval n a (Φ.compact_subset_domain n ha)).differentiableAt
  · intro a ha
    exact (T.analytic_currentEval n _ (S.current_image_subset_domain n
      ⟨a, ha, rfl⟩)).differentiableAt
  · intro a ha
    exact (S.analytic n.castSucc a ha).differentiableAt
  · intro a ha
    exact (S.analytic n.succ (Φ.eval n a) (Φ.mapsTo_eval_compact n ha)).differentiableAt
  · exact S.derivative_ne_zero n.castSucc
  · intro a ha
    exact S.derivative_ne_zero n.succ (Φ.eval n a) (Φ.mapsTo_eval_compact n ha)
  · exact S.conjugacy n
  · exact Φ.critical_marked n
  · exact S.fixes_marks n.castSucc

/-- Every empty history starts with the identity coordinates. -/
noncomputable def initial (T : FiniteTriangle Φ 0) : TriangleState T where
  coordinate _ := Homeomorph.refl ℂ
  smooth _ := contDiff_id
  smooth_inverse _ := contDiff_id
  terminal := rfl
  analytic _ := analyticOnNhd_id
  derivative_ne_zero _ _ _ := by simp
  fixes_marks _ _ _ := rfl
  identity_outside n := Fin.elim0 n
  conjugacy n := Fin.elim0 n

theorem exists_initial (T : FiniteTriangle Φ 0) : Nonempty (TriangleState T) :=
  ⟨initial T⟩

end TriangleState
end WanderingDynamics
