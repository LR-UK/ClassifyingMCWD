module
public import MCWDClassification.SmallDiscAutomorphisms
public import MCWDClassification.DiscOrbitDistance

@[expose] public section
open Set Function Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Compactness supplies the moving-point estimate used in the final
paragraph of Proposition 3.4. The points need not converge themselves. -/
theorem disc_displacement_tendsto_zero_on_compact
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (K : Set unitDisc) (hK : IsCompact K) (x : ℕ → unitDisc)
    (hx : ∀ n, x n ∈ K) :
    Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk
      (x n : ℂ) ((e n).val (x n) : ℂ)) atTop (𝓝 0) := by
  let : MetricSpace unitDisc := discMetricSpace
  let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall (fun n => hr.trans_le
      (RiemannDynamics.hyperbolicDistDisk_nonneg _ _))
  · intro ε hε
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ¬ RiemannDynamics.hyperbolicDistDisk
        (x n : ℂ) ((e n).val (x n) : ℂ) < ε := not_eventually.mp hnot
    obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨a, _, j, hj, ht⟩ := hK.tendsto_subseq (fun n => hx (k n))
    have he' := (he.comp hk.tendsto_atTop).comp hj.tendsto_atTop
    have hy := continuous_discAut_apply.continuousAt.tendsto.comp (he'.prodMk_nhds ht)
    have hd : Tendsto (fun n => dist (x (k (j n))) ((e (k (j n))).val (x (k (j n)))))
        atTop (𝓝 0) := by
      have haone : (1 : DiscAut).val a = a := rfl
      simpa only [Function.comp_apply, haone, dist_self] using ht.dist hy
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hd).2 ε hε).exists
    exact hbad (j n) hn

/-- In the paper the lifted points lie in one fixed hyperbolic ball by
Schwarz--Pick, and that ball is compact in the disc. -/
theorem disc_displacement_tendsto_zero_of_bounded
    (e : ℕ → DiscAut) (he : Tendsto e atTop (𝓝 1))
    (x : ℕ → unitDisc) (R : ℝ)
    (hx : ∀ n, RiemannDynamics.hyperbolicDistDisk 0 (x n : ℂ) ≤ R) :
    Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk
      (x n : ℂ) ((e n).val (x n) : ℂ)) atTop (𝓝 0) :=
  disc_displacement_tendsto_zero_on_compact e he _ (disc_sublevel_isCompact discZero R) x hx

/-- The bounded-lift conclusion with the preceding compactness/Hurwitz
hypotheses, matching the author's deck-transformation argument. -/
theorem disc_displacement_tendsto_zero_of_small_fixedPointFree
    (e : ℕ → DiscAut) (hfree : ∀ n a, (e n).val a ≠ a)
    (hzero : Tendsto (fun n => (e n).val discZero) atTop (𝓝 discZero))
    (x : ℕ → unitDisc) (R : ℝ)
    (hx : ∀ n, RiemannDynamics.hyperbolicDistDisk 0 (x n : ℂ) ≤ R) :
    Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk
      (x n : ℂ) ((e n).val (x n) : ℂ)) atTop (𝓝 0) :=
  disc_displacement_tendsto_zero_of_bounded e
    (discAut_tendsto_one_of_fixedPointFree_and_zero e hfree hzero) x R hx

end MCWDClassification
