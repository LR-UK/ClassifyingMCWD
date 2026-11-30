module
public import MCWDClassification.External.WanderingDynamics.CoordinateRows
public import FunctionTheory.Smooth.GeometricLimit

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {T : InfiniteTriangle Φ}

/-- The rowwise limit of the adaptive coordinates, with a smooth inverse,
the boundary Cauchy--Riemann condition, and the required fixed sets. -/
theorem exists_coordinate_row_limit
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (M : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1)
    (hstep : ∀ k (n : Fin (k + 1)),
      FunctionTheory.finiteSmoothNormOn (max (M n) (k - n + 1))
        (fun z => (S (k + 1)).coordinate n.castSucc z - (S k).coordinate n z) univ <
          ENNReal.ofReal (r n / 2 / 2 ^ (k - n))) (n : ℕ) :
    ∃ e : ℂ ≃ₜ ℂ,
      ContDiff ℝ ∞ (e : ℂ → ℂ) ∧ ContDiff ℝ ∞ (e.symm : ℂ → ℂ) ∧
      TendstoUniformly (fun i => (coordinateRow S n i : ℂ → ℂ)) (e : ℂ → ℂ) atTop ∧
      FunctionTheory.finiteSmoothNormOn (M n) (fun z => e z - z) univ ≤
        ENNReal.ofReal ((M n + 1 : ℕ) * r n) ∧
      EqOn (e : ℂ → ℂ) id (Φ.marks n) ∧
      EqOn (e : ℂ → ℂ) id (T.neighborhood n).carrierᶜ ∧
      ∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (e : ℂ → ℂ) a := by
  have Hstep : ∀ i,
      FunctionTheory.finiteSmoothNormOn (max (M n) (i + 1))
        (fun z => coordinateRow S n (i + 1) z - coordinateRow S n i z) univ <
          ENNReal.ofReal (r n / 2 / 2 ^ i) := by
    intro i
    have H := coordinateRow_increment S
      (fun k n => max (M n) (k - n + 1)) (fun k n => r n / 2 / 2 ^ (k - n)) hstep n i
    have Hindex : n + i - n = i := by omega
    simpa only [Hindex] using H
  obtain ⟨e, he, hei, hconv, hnorm, hfix, hcomp⟩ :=
    FunctionTheory.exists_smooth_complex_limit_of_geometric_Cm_steps
      (fun i => (coordinateRow S n i : ℂ → ℂ)) (coordinateRow_smooth S n)
      (fun z => by rw [coordinateRow_zero]; rfl) (M n) (r n) (hr n) (hr1 n)
      Hstep (Φ.compactSet n) (fun i a ha => (coordinateRow_analytic S n i a ha).differentiableAt)
  exact ⟨e, he, hei, hconv, hnorm,
    hfix _ (coordinateRow_fixes_marks S n),
    hfix _ (coordinateRow_identity_outside S n), hcomp⟩

end WanderingDynamics
