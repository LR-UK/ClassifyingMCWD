module
public import MCWDClassification.External.WanderingDynamics.CoordinateRows
public import MCWDClassification.External.WanderingDynamics.TriangleRowLimits

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

variable {Φ : MarkedHolomorphicSystem} {T : InfiniteTriangle Φ}

/-- The finite conjugacy identity in the rowwise indexing used for limits. -/
theorem coordinateRow_conjugacy
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (n i : ℕ) {a : ℂ} (ha : a ∈ Φ.compactSet n) :
    T.rowFunction n i (coordinateRow S n (i + 1) a) =
      coordinateRow S (n + 1) i (Φ.eval n a) := by
  let k := n + i + 1
  let j : Fin k := ⟨n, by dsimp [k]; omega⟩
  have H := ((S k).conjugacy j a ha).eq_of_nhds
  have HL : (S k).coordinate j.castSucc = coordinateRow S n (i + 1) := by
    symm
    have hk : n + (i + 1) = k := by dsimp [k]; omega
    exact (congrArg (fun l => (S l).coordinateAt n) hk).trans
      ((S k).coordinateAt_castSucc j)
  have HR : (S k).coordinate j.succ = coordinateRow S (n + 1) i := by
    symm
    have hk : (n + 1) + i = k := by dsimp [k]; omega
    exact (congrArg (fun l => (S l).coordinateAt (n + 1)) hk).trans
      ((S k).coordinateAt_succ j)
  have Hf : (T.finitePart k).currentEval j = T.rowFunction n i := by
    rw [T.currentEval_finitePart]
    rfl
  rw [HL, HR, Hf] at H
  exact H

/-- Uniform row limits and smooth coordinate limits retain the conjugacy
on every model compact set. Identity outside the row domain ensures that
the limiting coordinate image remains inside that domain. -/
theorem conjugacy_of_triangle_limits
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (f : ℕ → ℂ → ℂ) (Θ : ℕ → ℂ ≃ₜ ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (T.neighborhood n).carrier)
    (hflim : ∀ n, TendstoUniformlyOn (T.rowFunction n) (f n) atTop
      (T.neighborhood n).carrier)
    (hΘlim : ∀ n, TendstoUniformly (fun i => (coordinateRow S n i : ℂ → ℂ))
      (Θ n : ℂ → ℂ) atTop)
    (hfix : ∀ n, EqOn (Θ n : ℂ → ℂ) id (T.neighborhood n).carrierᶜ)
    (n : ℕ) :
    EqOn (fun z => f n (Θ n z)) (fun z => Θ (n + 1) (Φ.eval n z)) (Φ.compactSet n) := by
  intro a ha
  have haU := (T.neighborhood n).contains_compact ha
  have hΘa : Θ n a ∈ (T.neighborhood n).carrier := by
    by_contra h
    have H := hfix n h
    have He : Θ n a = a := (Θ n).injective H
    rw [He] at h
    exact h haU
  have Hshift : Tendsto (fun i : ℕ => i + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun i hi => by omega⟩
  have HΘ := ((hΘlim n).tendsto_at a).comp Hshift
  have HL := FunctionTheory.tendsto_uniformlyOn_at_moving_points
    (T.neighborhood n).isOpen (hflim n) HΘ hΘa (hf n _ hΘa).continuousAt
  have HE : (fun i => T.rowFunction n i (coordinateRow S n (i + 1) a)) =
      (fun i => coordinateRow S (n + 1) i (Φ.eval n a)) := by
    funext i
    exact coordinateRow_conjugacy S n i ha
  dsimp only [Function.comp_def] at HL
  rw [HE] at HL
  exact tendsto_nhds_unique HL ((hΘlim (n + 1)).tendsto_at (Φ.eval n a))

end WanderingDynamics
