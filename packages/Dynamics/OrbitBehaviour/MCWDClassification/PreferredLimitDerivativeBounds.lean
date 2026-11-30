module
public import MCWDClassification.PreferredLimitDerivatives
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The finite chain-rule product loses at most the sum of its defects. -/
theorem one_sub_prod_le_sum_defects (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (n : ℕ) :
    1 - ∏ i ∈ Finset.range n, a i ≤ ∑ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (∏ i ∈ Finset.range n, a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => ha i) (fun i _ => ha1 i)
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hn := ha1 n
    have hm := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)
    nlinarith

/-- The derivative at zero of any preferred limit is within the summable
remaining distortion defect of one. This bound is uniform over the choice
of subsequential limit at the given starting time. -/
theorem PreferredDiscLift.limit_derivative_defect_le_tail
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (j : ℕ) (k : ℕ → ℕ) (G : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1)) :
    0 ≤ 1 - (deriv G 0).re ∧
      1 - (deriv G 0).re ≤ ∑' i, (1 - F.distortion (j + i) z) := by
  have hd (n : ℕ) : DifferentiableOn ℂ
      (planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
      (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp
      (L.pointed_lifted_iterate j (k n)).1)
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((hlim.deriv (Eventually.of_forall hd) isOpen_ball).tendsto_at
      (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have htail : Summable (fun i => 1 - F.distortion (j + i) z) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff j).mpr hs
  constructor
  · apply ge_of_tendsto ht'
    filter_upwards [] with n
    simp only [Function.comp_apply, L.lifted_iterate_derivative, Complex.ofReal_re]
    exact sub_nonneg.mpr (Finset.prod_le_one₀
      (fun i _ => F.distortion_nonneg (j + i) z)
      (fun i _ => F.distortion_le_one (j + i) z))
  · apply le_of_tendsto ht'
    filter_upwards [] with n
    simp only [Function.comp_apply, L.lifted_iterate_derivative, Complex.ofReal_re]
    exact (one_sub_prod_le_sum_defects (fun i => F.distortion (j + i) z)
      (fun i => F.distortion_nonneg (j + i) z)
      (fun i => F.distortion_le_one (j + i) z) (k n)).trans
      (htail.sum_le_tsum (Finset.range (k n))
        (fun i _ => sub_nonneg.mpr (F.distortion_le_one (j + i) z)))

end MCWDClassification
