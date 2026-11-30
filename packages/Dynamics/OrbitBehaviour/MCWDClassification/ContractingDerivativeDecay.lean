module
public import MCWDClassification.LiftedOrbitDistortion

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The disc density has a fixed positive lower bound. -/
theorem one_le_discDensity (x : unitDisc) : 1 ≤ AreaDeficit.discDensity x := by
  have hx : ‖(x : ℂ)‖ < 1 := mem_ball_zero_iff.mp x.property
  have hd : 0 < 1 - ‖(x : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (x : ℂ)]
  unfold AreaDeficit.discDensity AreaDeficit.discDenom
  rw [Complex.normSq_eq_norm_sq]
  apply (le_div_iff₀ hd).mpr
  nlinarith [sq_nonneg ‖(x : ℂ)‖]

/-- Hyperbolic distortion controls the Euclidean derivative at each fixed
point; the image density contributes a factor at least one. -/
theorem derivative_norm_le_density_mul_distortion
    (g : unitDisc → unitDisc) (x : unitDisc) :
    ‖deriv (planeExtension (fun u => (g u : ℂ))) x‖ ≤
      discMapDistortion g x * AreaDeficit.discDensity x := by
  have hx := ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp x.property))
  have he : discMapDistortion g x * AreaDeficit.discDensity x =
      AreaDeficit.discDensity (g x) * ‖deriv (planeExtension (fun u => (g u : ℂ))) x‖ := by
    exact div_mul_cancel₀ _ hx
  rw [he]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_discDensity (g x))

/-- The derivative decay used to identify the contracting limit function. -/
theorem PreferredDiscLift.iterate_derivative_tendsto_zero_of_contracting
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyContracting) (x : unitDisc) :
    Tendsto (fun n => deriv (planeExtension
      (fun u => (liftedDiscIterate L.map 0 n u : ℂ))) x) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (L.iterate_discDistortion_tendsto_zero_of_contracting hF x).mul_const
    (AreaDeficit.discDensity x)
  have ht0 : Tendsto (fun n => discMapDistortion (liftedDiscIterate L.map 0 n) x *
      AreaDeficit.discDensity x) atTop (𝓝 0) := by simpa only [zero_mul] using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun n => norm_nonneg _) (fun n => derivative_norm_le_density_mul_distortion _ x)

end MCWDClassification
