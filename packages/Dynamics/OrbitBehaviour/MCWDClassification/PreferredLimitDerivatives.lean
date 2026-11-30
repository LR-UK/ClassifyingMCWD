module
public import MCWDClassification.PreferredLiftNormality

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The chain-rule product for the preferred lifted iterate at zero. -/
theorem lifted_iterate_derivative (L : PreferredDiscLift F z) (j n : ℕ) :
    deriv (planeExtension (fun u => (liftedDiscIterate L.map j n u : ℂ))) 0 =
      ((∏ i ∈ Finset.range n, F.distortion (j + i) z : ℝ) : ℂ) := by
  induction n with
  | zero =>
    have he : planeExtension (fun u : unitDisc => (u : ℂ)) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with w hw
      exact planeExtension_coe _ (⟨w, hw⟩ : unitDisc)
    simp only [liftedDiscIterate, id_eq, Finset.range_zero, Finset.prod_empty,
      Complex.ofReal_one, he.deriv_eq, deriv_id]
  | succ n ih =>
    have hchain := planeExtension_deriv_comp
      (g := fun u => (L.map (j + n) u : ℂ))
      (h := liftedDiscIterate L.map j n) (w := discZero)
      (((mdifferentiable_subtype_val unitDisc).comp (L.holomorphic (j + n))) _)
      ((L.pointed_lifted_iterate j n).1 discZero)
    rw [(L.pointed_lifted_iterate j n).2] at hchain
    change deriv (planeExtension (fun u => (liftedDiscIterate L.map j (n + 1) u : ℂ))) 0 =
      deriv (planeExtension (fun u => (L.map (j + n) u : ℂ))) 0 *
        deriv (planeExtension (fun u => (liftedDiscIterate L.map j n u : ℂ))) 0 at hchain
    rw [hchain, L.derivative_eq, ih, Finset.prod_range_succ, Complex.ofReal_mul, mul_comm]

/-- The real nonnegative derivative normalisation is preserved by all
locally uniform limits used at lines 660--663 of Lemma 4.1. -/
theorem lifted_iterate_limit_derivative_nonnegative
    (L : PreferredDiscLift F z) (j : ℕ) (k : ℕ → ℕ) (G : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1)) :
    (deriv G 0).im = 0 ∧ 0 ≤ (deriv G 0).re := by
  have hd (n : ℕ) : DifferentiableOn ℂ
      (planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
      (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp
      (L.pointed_lifted_iterate j (k n)).1)
  have ht := (hlim.deriv (Eventually.of_forall hd) isOpen_ball).tendsto_at
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hi := Complex.continuous_im.continuousAt.tendsto.comp ht
  change Tendsto (fun n => (deriv (planeExtension (fun u =>
    (liftedDiscIterate L.map j (k n) u : ℂ))) 0).im) atTop (𝓝 (deriv G 0).im) at hi
  simp only [L.lifted_iterate_derivative, Complex.ofReal_im] at hi
  refine ⟨(tendsto_nhds_unique hi tendsto_const_nhds), ?_⟩
  apply ge_of_tendsto hr
  filter_upwards [] with n
  simp only [Function.comp_apply, L.lifted_iterate_derivative, Complex.ofReal_re]
  exact Finset.prod_nonneg (fun i _ => F.distortion_nonneg (j + i) z)

end PreferredDiscLift
end MCWDClassification
