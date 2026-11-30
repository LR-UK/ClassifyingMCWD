module
public import MCWDClassification.External.WanderingDynamics.RealisationGeometry
public import MCWDClassification.External.WanderingDynamics.PreimageTailClosure
public import FunctionTheory.Meromorphic.RationalInfinity

@[expose] public section

open Set Filter Bornology
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Preimage accumulation on a nonempty compact boundary forces nonempty
target sets at arbitrarily late indices. -/
theorem arbitrarily_late_nonempty_targets
    {Φ : MarkedHolomorphicSystem} (T : InfiniteTriangle Φ)
    (h : ℕ → ℂ → ℂ) (Θ : ℂ ≃ₜ ℂ) (Q : ℕ → Set ℂ)
    (hpre : ∀ n j₀, Θ '' frontier (Φ.compactSet n) ⊆
      closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T h n j (Q j)))
    (hne : ∃ n, (Φ.compactSet n).Nonempty) :
    ∀ i : ℕ, ∃ (j : ℕ) (q : ℂ), i ≤ j ∧ q ∈ Q j := by
  obtain ⟨N, hN⟩ := hne
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.mpr ⟨hN, (Φ.isCompact N).ne_univ⟩
  intro i
  by_contra H
  have hQempty : ∀ j, i ≤ j → Q j = ∅ := by
    intro j hj
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact H ⟨j, q, hj, hq⟩
  have hunion : (⋃ j, ⋃ (_ : i ≤ j), finitePreimageOnDomains T h N j (Q j)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
    have Hmem := hzj.2
    rw [hQempty j hj] at Hmem
    exact Hmem
  have Ha := hpre N i ⟨a, ha, rfl⟩
  rw [hunion, closure_empty] at Ha
  exact Ha

/-- The model and barrier sequences force the global map to be
nonrational whenever at least one prescribed compact set is nonempty. -/
theorem not_rational_of_realisation_barriers
    {Φ : MarkedHolomorphicSystem} (Γ : RealisationGeometry Φ)
    (T : InfiniteTriangle Φ) (h : ℕ → ℂ → ℂ)
    (Θ : ℂ ≃ₜ ℂ) (g : ℂ → ℂ) (hg : MeromorphicNFOn g univ)
    (hmodelW : ∀ n, Θ '' Φ.compactSet n ⊆ Γ.working n)
    (hmodelmap : ∀ n, MapsTo g (Θ '' Φ.compactSet n) (Θ '' Φ.compactSet (n + 1)))
    (Q : ℕ → Set ℂ) (hQW : ∀ n, Q n ⊆ Γ.working n)
    (R : ℝ) (hQbound : ∀ n q, q ∈ Q n → ‖g q‖ ≤ R)
    (hpre : ∀ n j₀, Θ '' frontier (Φ.compactSet n) ⊆
      closure (⋃ j, ⋃ (_ : j₀ ≤ j), finitePreimageOnDomains T h n j (Q j)))
    (hne : ∃ n, (Φ.compactSet n).Nonempty) :
    ¬ FunctionTheory.IsRationalMeromorphic g := by
  classical
  obtain ⟨N, hN⟩ := hne
  have hmodelNe : ∀ i, (Θ '' Φ.compactSet (N + i)).Nonempty := by
    intro i
    induction i with
    | zero => simpa only [Nat.add_zero] using hN.image Θ
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨g a, by simpa only [Nat.add_assoc] using hmodelmap (N + i) ha⟩
  choose a ha using hmodelNe
  have htargets := arbitrarily_late_nonempty_targets T h Θ Q hpre ⟨N, hN⟩
  choose j q hj hq using htargets
  have Ha : Tendsto a atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop.mpr
    intro S
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Γ.escape S)
    filter_upwards [eventually_ge_atTop J] with i hi
    exact (hJ (N + i) (by omega) (a i) (hmodelW (N + i) (ha i))).le
  have Hga : Tendsto (fun i => g (a i)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop.mpr
    intro S
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Γ.escape S)
    filter_upwards [eventually_ge_atTop J] with i hi
    exact (hJ (N + i + 1) (by omega) (g (a i))
      (hmodelW (N + i + 1) (hmodelmap (N + i) (ha i)))).le
  have Hq : Tendsto q atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop.mpr
    intro S
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Γ.escape S)
    filter_upwards [eventually_ge_atTop J] with i hi
    exact (hJ (j i) (hi.trans (hj i)) (q i) (hQW (j i) (hq i))).le
  exact FunctionTheory.not_rational_meromorphic_of_two_sequences hg a q Ha Hq Hga R
    (fun i => hQbound (j i) (q i) (hq i))

end WanderingDynamics
