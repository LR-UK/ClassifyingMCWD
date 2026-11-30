module
public import MCWDClassification.PreferredTailMapConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem PreferredDiscLift.selected_limit_derivatives_tendsto_one
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (start : ℕ → ℕ) (hstart : Tendsto start atTop atTop)
    (k : ℕ → ℕ → ℕ) (G : ℕ → ℂ → ℂ)
    (hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map (start j) (k j n) u : ℂ)))
      (G j) atTop (ball (0 : ℂ) 1)) :
    Tendsto (fun j => deriv (G j) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun j => ∑' i, (1 - F.distortion (j + i) z)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun i => 1 - F.distortion i z)
  have htStart := ht.comp hstart
  have hb := fun j => L.limit_derivative_defect_le_tail hs (start j) (k j) (G j) (hlim j)
  have hd : Tendsto (fun j => 1 - (deriv (G j) 0).re) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htStart
      (fun j => (hb j).1) (fun j => (hb j).2)
  have hr : Tendsto (fun j => (deriv (G j) 0).re) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have he : ∀ j, ((deriv (G j) 0).re : ℂ) = deriv (G j) 0 := by
    intro j
    apply Complex.ext
    · rfl
    · simpa using (L.lifted_iterate_limit_derivative_nonnegative (start j) (k j) (G j) (hlim j)).1.symm
  change Tendsto (fun j => ((deriv (G j) 0).re : ℂ)) atTop (𝓝 (1 : ℂ)) at hc
  exact hc.congr' (Eventually.of_forall he)


/-- The same tail-limit convergence along any starting times tending to infinity. -/
theorem PreferredDiscLift.selected_limit_maps_tendsto_id
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (start : ℕ → ℕ) (hstart : Tendsto start atTop atTop)
    (k : ℕ → ℕ → ℕ) (G : ℕ → ℂ → ℂ)
    (hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map (start j) (k j n) u : ℂ)))
      (G j) atTop (ball (0 : ℂ) 1))
    (hhol : ∀ j, DifferentiableOn ℂ (G j) (ball (0 : ℂ) 1))
    (hmap : ∀ j, MapsTo (G j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hzero : ∀ j, G j 0 = 0) :
    TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1) :=
  pointed_planeMaps_tendsto_id_of_derivative_tendsto_one G hhol hmap hzero
    (L.selected_limit_derivatives_tendsto_one hs start hstart k G hlim)

end MCWDClassification
