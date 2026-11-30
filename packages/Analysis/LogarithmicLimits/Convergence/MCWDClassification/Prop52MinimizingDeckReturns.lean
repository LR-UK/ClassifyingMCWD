module
public import MCWDClassification.ThinSystemRegularNeighborhoods
public import MCWDClassification.NontrivialLifts
public import MCWDClassification.SimplyConnectedContraction
public import MCWDClassification.SmallDiscAutomorphisms
public import MCWDClassification.ConnectedHyperbolicBalls

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The actual thin-system data supplies origin-displacement minimisers,
as chosen at the start of Proposition 5.2, and these minimisers tend to
identity. Minimality is retained in the conclusion rather than discarded
by the earlier small-return existence wrapper. -/
theorem prop52_exists_minimizing_small_deck_returns
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)),
      (∀ n, γ n ≠ 1) ∧ Tendsto (fun n => (γ n).val) atTop (𝓝 1) ∧
      ∀ n (δ : discDeckGroup (P.cover (n + A.cutoff))), δ ≠ 1 → ‖((γ n).val.val discZero : ℂ)‖ ≤ ‖(δ.val.val discZero : ℂ)‖ := by
  have hnot (n : ℕ) : ¬ SimplyConnectedSpace (F.U (n + A.cutoff)) := by
    intro hSC
    let : SimplyConnectedSpace (F.U (n + A.cutoff)) := hSC
    have heq : (A.deck n).val.val discZero = discZero :=
      (P.cover (n + A.cutoff)).injective_of_simplyConnected ((A.deck n).property discZero)
    exact discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (A.deck n)
      (A.deck_nonidentity n) discZero heq
  choose b hb hneq hpos hmin using fun n =>
    exists_minimising_nontrivial_lift (P.cover (n + A.cutoff)) (hnot n) discZero
  choose γ hγ using fun n => exists_discDeckGroup_element (P.cover (n + A.cutoff))
    discZero (b n) (hb n).symm
  have hne (n : ℕ) : γ n ≠ 1 := by
    intro hn
    apply hneq n
    rw [← hγ n, hn]
    rfl
  have hdeck0 : Tendsto (fun n => (A.deck n).val.val discZero) atTop (𝓝 discZero) :=
    (continuous_discAut_eval discZero).continuousAt.tendsto.comp A.deck_limit
  have hd : Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ))
      atTop (𝓝 0) := by
    have hright : Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk 0
        ((A.deck n).val.val discZero : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, discZero, RiemannDynamics.hyperbolicDistDisk_self] using
        (disc_distance_continuous discZero).continuousAt.tendsto.comp hdeck0
    exact squeeze_zero (fun _ => RiemannDynamics.hyperbolicDistDisk_nonneg _ _)
      (fun n => hmin n ((A.deck n).val.val discZero) ((A.deck n).property discZero)
        (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (A.deck n)
          (A.deck_nonidentity n) discZero)) hright
  have hbconv : Tendsto b atTop (𝓝 discZero) := by
    let : MetricSpace unitDisc := discMetricSpace
    let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk (b n : ℂ) 0) atTop (𝓝 0)
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using hd
  have hγzero : Tendsto (fun n => (γ n).val.val discZero) atTop (𝓝 discZero) := by
    simpa only [hγ] using hbconv
  refine ⟨γ, hne, discAut_tendsto_one_of_fixedPointFree_and_zero (fun n => (γ n).val)
    (fun n a => discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (γ n) (hne n) a)
    hγzero, ?_⟩
  intro n δ hδ
  by_contra hn
  have hlt := disc_distance_zero_lt_of_norm_lt (δ.val.val discZero)
    ((γ n).val.val discZero) (lt_of_not_ge hn)
  have hle := hmin n (δ.val.val discZero) (δ.property discZero)
    (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) δ hδ discZero)
  rw [← hγ n] at hle
  exact not_lt_of_ge hle hlt

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData