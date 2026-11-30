module
public import MCWDClassification.External.WanderingDynamics.ObservedTriangleInduction
public import MCWDClassification.External.WanderingDynamics.ColumnRowLimits
public import MCWDClassification.External.WanderingDynamics.CoordinateRows
public import FunctionTheory.Topology.TailClosure

@[expose] public section

open Set Filter Metric
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Preimages with every intermediate evaluation in its actual row domain. -/
def finitePreimageOnDomains {Φ : MarkedHolomorphicSystem}
    (T : InfiniteTriangle Φ) (f : ℕ → ℂ → ℂ) (n j : ℕ) (P : Set ℂ) : Set ℂ :=
  {z | (∀ l < j - n, FunctionTheory.finiteComposition (fun k => f (n + k)) l z ∈
      (T.neighborhood (n + l)).carrier) ∧
    FunctionTheory.finiteComposition (fun k => f (n + k)) (j - n) z ∈ P}

theorem coordinateAt_tendsto {Φ : MarkedHolomorphicSystem} {T : InfiniteTriangle Φ}
    (S : (k : ℕ) → TriangleState (T.finitePart k)) (n : ℕ) {Θ : ℂ → ℂ}
    (hΘ : TendstoUniformly (fun i => (coordinateRow S n i : ℂ → ℂ)) Θ atTop)
    (a : ℂ) :
    Tendsto (fun j => (S j).coordinateAt n a) atTop (𝓝 (Θ a)) := by
  apply (tendsto_add_atTop_iff_nat n).mp
  have H := hΘ.tendsto_at a
  have heq : (fun i => coordinateRow S n i a) =
      (fun i => (S (i + n)).coordinateAt n a) := by
    funext i
    unfold coordinateRow
    exact congrArg (fun k => (S k).coordinateAt n a) (Nat.add_comm n i)
  rwa [heq] at H

/-- The preimage accumulation argument only needs a row preimage property
at each finite stage and a summable budget for each stage's map-error
tolerance. This form allows the observation tolerances to be selected from
the finite compact-set prefixes in Proposition 4.6. -/
theorem preimage_tail_closure_of_row_properties
    {Φ : MarkedHolomorphicSystem} (K : InvariantCompacts Φ)
    (T : InfiniteTriangle Φ)
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (δhat ρ : ℕ → ℝ)
    (hobs : ∀ j (n : Fin j),
      RowPreimageProperty K (T.finitePart j) (S j) n (δhat j) (ρ j))
    (hbudget : ∀ j k, j ≤ k → (T.finitePart (k + 1)).ColumnClose
      (ρ j / 2 / 2 ^ (k - j)))
    (f : ℕ → ℂ → ℂ) (Θ : ℕ → ℂ → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (T.neighborhood n).carrier)
    (hflim : ∀ n, TendstoUniformlyOn (T.rowFunction n) (f n) atTop
      (T.neighborhood n).carrier)
    (hΘlim : ∀ n, TendstoUniformly (fun i => (coordinateRow S n i : ℂ → ℂ))
      (Θ n) atTop)
    (Q : ℕ → Set ℂ)
    (hQ : ∀ j q, q ∈ K.compactSet j → infEDist q (Q j) ≤
      ENNReal.ofReal (δhat j))
    (n j₀ : ℕ) :
    Θ n '' K.compactSet n ⊆
      closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T f n j (Q j)) := by
  rintro _ ⟨a, ha, rfl⟩
  have Hnear : ∀ᶠ j in atTop, ∃ z ∈ finitePreimageOnDomains T f n j (Q j),
      dist ((S j).coordinateAt n a) z ≤ (1 : ℝ) / (j + 1 : ℕ) := by
    filter_upwards [eventually_gt_atTop n] with j hj
    have H := hobs j ⟨n, hj⟩
    have Hanalytic : ∀ m < j,
        AnalyticOnNhd ℂ (f m) ((T.finitePart j).rowDomainAt m) := by
      intro m hm
      rw [T.rowDomainAt_finitePart hm]
      exact hf m
    have Hclose : ∀ m < j, ∀ z ∈ (T.finitePart j).rowDomainAt m,
        ‖(T.finitePart j).referenceMap m z - f m z‖ ≤ ρ j := by
      intro m hm z hz
      rw [T.rowDomainAt_finitePart hm] at hz
      exact T.columnRow_limit_bound hm (hbudget j) (hflim m) hz
    obtain ⟨z, hvalid, hzP, hdist⟩ := H f (Q j) Hanalytic Hclose (hQ j) a ha
    refine ⟨z, ⟨?_, hzP⟩, hdist.le⟩
    intro l hl
    have hm : n + l < j := by omega
    have Hz := hvalid l hl
    rwa [T.rowDomainAt_finitePart hm] at Hz
  apply FunctionTheory.mem_closure_iUnion_tail_of_approximations
    (coordinateAt_tendsto S n (hΘlim n) a) _ _ Hnear j₀
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0))

/-- All finite preimage observations survive in the row limits. Nearby
preimages of arbitrarily late target sets accumulate at every limiting
point of the prescribed invariant compact sets. -/
theorem preimage_tail_closure_of_observations
    {Φ : MarkedHolomorphicSystem} (K : InvariantCompacts Φ)
    (T : InfiniteTriangle Φ)
    (S : (k : ℕ) → TriangleState (T.finitePart k))
    (hbudget : ∀ j k, j ≤ k → (T.finitePart (k + 1)).ColumnClose
      ((preimageObservation K (T.finitePart j) (S j)).mapTolerance / 2 / 2 ^ (k - j)))
    (f : ℕ → ℂ → ℂ) (Θ : ℕ → ℂ → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (T.neighborhood n).carrier)
    (hflim : ∀ n, TendstoUniformlyOn (T.rowFunction n) (f n) atTop
      (T.neighborhood n).carrier)
    (hΘlim : ∀ n, TendstoUniformly (fun i => (coordinateRow S n i : ℂ → ℂ))
      (Θ n) atTop)
    (Q : ℕ → Set ℂ)
    (hQ : ∀ j q, q ∈ K.compactSet j → infEDist q (Q j) ≤
      ENNReal.ofReal (preimageObservation K (T.finitePart j) (S j)).targetTolerance)
    (n j₀ : ℕ) :
    Θ n '' K.compactSet n ⊆
      closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T f n j (Q j)) := by
  exact preimage_tail_closure_of_row_properties K T S
    (fun j => (preimageObservation K (T.finitePart j) (S j)).targetTolerance)
    (fun j => (preimageObservation K (T.finitePart j) (S j)).mapTolerance)
    (fun j n => (preimageObservation K (T.finitePart j) (S j)).property n)
    hbudget f Θ hf hflim hΘlim Q hQ n j₀

end WanderingDynamics
