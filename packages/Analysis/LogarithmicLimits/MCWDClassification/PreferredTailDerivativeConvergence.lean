module
public import MCWDClassification.PreferredLimitDerivativeBounds

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- For any selection of preferred limits at successively later starting
times, summable distortion defects force their derivatives at zero to one.
The estimate is independent of the chosen subsequences. -/
theorem PreferredDiscLift.tail_limit_derivatives_tendsto_one
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (k : ℕ → ℕ → ℕ) (G : ℕ → ℂ → ℂ)
    (hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k j n) u : ℂ)))
      (G j) atTop (ball (0 : ℂ) 1)) :
    Tendsto (fun j => deriv (G j) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun j => ∑' i, (1 - F.distortion (j + i) z)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (fun i => 1 - F.distortion i z)
  have hb := fun j => L.limit_derivative_defect_le_tail hs j (k j) (G j) (hlim j)
  have hd : Tendsto (fun j => 1 - (deriv (G j) 0).re) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (hb j).1) (fun j => (hb j).2)
  have hr : Tendsto (fun j => (deriv (G j) 0).re) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have he : ∀ j, ((deriv (G j) 0).re : ℂ) = deriv (G j) 0 := by
    intro j
    apply Complex.ext
    · rfl
    · simpa using (L.lifted_iterate_limit_derivative_nonnegative j (k j) (G j) (hlim j)).1.symm
  change Tendsto (fun j => ((deriv (G j) 0).re : ℂ)) atTop (𝓝 (1 : ℂ)) at hc
  exact hc.congr' (Eventually.of_forall he)

end MCWDClassification
