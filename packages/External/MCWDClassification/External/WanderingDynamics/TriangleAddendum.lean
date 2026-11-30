module
public import MCWDClassification.External.WanderingDynamics.PreimageTailClosure
public import MCWDClassification.External.WanderingDynamics.CoordinateRowLimits
public import MCWDClassification.External.WanderingDynamics.TriangleLimitConjugacy

@[expose] public section

open Set Filter Metric
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- The main triangle theorem together with its preimage-density addendum.
The two tolerance functions depend only on finite histories. The conclusion
holds for arbitrary target sets, with all intermediate compositions restricted
to their actual row domains. -/
theorem exists_triangle_conjugacy_with_preimages_representatives
    (Φ : MarkedHolomorphicSystem) (K : InvariantCompacts Φ) (M : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (δ : (k : ℕ) → FiniteTriangle Φ k → ModelNeighborhood Φ k → ℝ)
      (δhat : (j : ℕ) → FiniteTriangle Φ j → ℝ),
      (∀ k T U, 0 < δ k T U) ∧
      (∀ j T, 0 < δhat j T) ∧
      ∀ T : InfiniteTriangle Φ,
        (∀ k, (T.finitePart (k + 1)).ColumnClose
          (δ k (T.finitePart k) (T.neighborhood k))) →
        ∃ (f : ℕ → ℂ → ℂ) (Θ : ℕ → ℂ ≃ₜ ℂ), (∀ n,
          AnalyticOnNhd ℂ (f n) (T.neighborhood n).carrier ∧
          TendstoUniformlyOn (T.rowFunction n) (f n) atTop (T.neighborhood n).carrier ∧
          ContDiff ℝ ∞ (Θ n : ℂ → ℂ) ∧ ContDiff ℝ ∞ ((Θ n).symm : ℂ → ℂ) ∧
          FunctionTheory.finiteSmoothNormOn (M n) (fun z => Θ n z - z) univ ≤
            ENNReal.ofReal (ε n) ∧
          EqOn (Θ n : ℂ → ℂ) id (Φ.marks n) ∧
          EqOn (Θ n : ℂ → ℂ) id (T.neighborhood n).carrierᶜ ∧
          (∀ a ∈ Φ.compactSet n, DifferentiableAt ℂ (Θ n : ℂ → ℂ) a) ∧
          EqOn (fun z => f n (Θ n z)) (fun z => Θ (n + 1) (Φ.eval n z))
            (Φ.compactSet n)) ∧
          ∀ Q : ℕ → Set ℂ,
            (∀ j q, q ∈ K.compactSet j →
              infEDist q (Q j) ≤ ENNReal.ofReal (δhat j (T.finitePart j))) →
            ∀ n j₀, Θ n '' K.compactSet n ⊆
              closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T f n j (Q j)) := by
  classical
  let r : ℕ → ℝ := fun n => min (ε n / (M n + 1 : ℕ)) (1 / 2)
  have hr : ∀ n, 0 < r n := by
    intro n
    exact lt_min (div_pos (hε n) (by positivity)) (by norm_num)
  have hr1 : ∀ n, r n < 1 := by
    intro n
    exact (min_le_right _ _).trans_lt (by norm_num)
  have Hbudget : ∀ n, (M n + 1 : ℕ) * r n ≤ ε n := by
    intro n
    have hd : (0 : ℝ) < (M n + 1 : ℕ) := by positivity
    have H := (le_div_iff₀ hd).mp (show r n ≤ ε n / (M n + 1 : ℕ) from min_le_left _ _)
    simpa only [mul_comm] using H
  let m : ℕ → ℕ → ℕ := fun k n => max (M n) (k - n + 1)
  let e : ℕ → ℕ → ℝ := fun k n => r n / 2 / 2 ^ (k - n)
  have he : ∀ k n, n ≤ k → 0 < e k n := by
    intro k n _
    dsimp [e]
    exact div_pos (div_pos (hr n) (by norm_num)) (by positivity)
  let b : ℕ → ℝ := fun k => 1 / 2 / 2 ^ k
  have hb : ∀ k, 0 < b k := by intro k; dsimp [b]; positivity
  have hbsum : Summable b := summable_geometric_two' 1
  obtain ⟨δ, δhat, hδ, hδb, hδhat, Hδ⟩ :=
    exists_observed_triangle_states Φ K m e he b hb
  refine ⟨δ, δhat, hδ, hδhat, ?_⟩
  intro T hT
  obtain ⟨S, _, HS, Htarget, HbudgetSaved⟩ := Hδ T hT
  have Hclose : ∀ k, (T.finitePart (k + 1)).ColumnClose (b k) :=
    fun k => (hT k).mono (hδb k (T.finitePart k) (T.neighborhood k))
  choose f hf hflim using (fun n => T.exists_analytic_row_limit b hbsum Hclose n)
  choose Θ hΘ hΘinv hΘlim hΘnorm hΘmarks hΘout hΘcomplex using
    (fun n => exists_coordinate_row_limit S M r hr hr1 HS n)
  refine ⟨f, Θ, ?_, ?_⟩
  · intro n
    exact ⟨hf n, hflim n, hΘ n, hΘinv n,
      (hΘnorm n).trans (ENNReal.ofReal_le_ofReal (Hbudget n)),
      hΘmarks n, hΘout n, hΘcomplex n,
      conjugacy_of_triangle_limits S f Θ hf hflim hΘlim hΘout n⟩
  · intro Q hQ n j₀
    apply preimage_tail_closure_of_observations K T S HbudgetSaved f
      (fun n => (Θ n : ℂ → ℂ)) hf hflim hΘlim Q _ n j₀
    intro j q hq
    rw [← Htarget j]
    exact hQ j q hq

end WanderingDynamics
