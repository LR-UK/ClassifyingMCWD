module
public import MCWDClassification.PreferredLimitDerivativeBounds
public import MCWDClassification.PreferredMapIdentity
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold BigOperators
noncomputable section
namespace MCWDClassification

/-- A product of numbers in [0,1] is bounded above by each factor. -/
theorem prod_range_le_factor (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) {j n : ℕ} (hj : j < n) :
    (∏ i ∈ Finset.range n, a i) ≤ a j := by
  simpa only [Finset.prod_singleton] using
    (Finset.prod_le_prod_of_subset_of_le_one₀
      (s := {j}) (t := Finset.range n) (f := a)
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hj))
      (fun i _ => h0 i) (fun i _ _ => h1 i))

/-- The chain-rule distortion bound at zero, passed to the preferred limit.
This is the strict-distortion argument at manuscript lines 693--697. -/
theorem PreferredDiscLift.limit_derivative_le_later_distortion
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k j : ℕ) (G : ℂ → ℂ)
    (hlim : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
      G atTop (ball (0 : ℂ) 1)) :
    (deriv G 0).re ≤ F.distortion (k + j) z := by
  have hd (n : ℕ) : DifferentiableOn ℂ
      (planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
      (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp
      (L.pointed_lifted_iterate k n).1)
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    ((hlim.deriv (Eventually.of_forall hd) isOpen_ball).tendsto_at
      (mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  apply le_of_tendsto ht
  filter_upwards [eventually_gt_atTop j] with n hn
  simp only [Function.comp_apply, L.lifted_iterate_derivative, Complex.ofReal_re]
  exact prod_range_le_factor (fun i => F.distortion (k + i) z)
    (fun i => F.distortion_nonneg (k + i) z)
    (fun i => F.distortion_le_one (k + i) z) hn

/-- A nonidentity map at a later time excludes an identity limit at time k. -/
theorem PreferredDiscLift.limit_ne_id_of_later_map_ne_id
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k j : ℕ) (G : unitDisc → unitDisc)
    (hlim : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) G atTop)
    (hj : L.map (k + j) ≠ id) : G ≠ id := by
  intro he
  have hb := L.limit_derivative_le_later_distortion k j
    (planeExtension (fun u => (G u : ℂ)))
    ((locallyUniform_disc_iff_planeExtension _ _).mp hlim)
  have hd : deriv (planeExtension (fun u : unitDisc => (u : ℂ))) 0 = 1 := by
    have hsame : planeExtension (fun u : unitDisc => (u : ℂ)) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with x hx
      exact planeExtension_coe _ (⟨x, hx⟩ : unitDisc)
    simpa only [deriv_id] using hsame.deriv_eq
  simp only [he, id_eq, hd, Complex.one_re] at hb
  exact hj ((L.map_eq_id_iff_distortion_eq_one (k + j)).mpr
    (le_antisymm (F.distortion_le_one (k + j) z) hb))

end MCWDClassification
