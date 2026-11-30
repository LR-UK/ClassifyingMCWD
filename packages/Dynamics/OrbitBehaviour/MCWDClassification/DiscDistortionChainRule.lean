module
public import MCWDClassification.PreferredLiftNormality
public import MCWDClassification.LiftDistortionTransport

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Manifold BigOperators Topology
noncomputable section
namespace MCWDClassification

/-- The disc density expression already identified with intrinsic distortion
by hyperbolicDistortion_lift_formula. -/
def discMapDistortion (g : unitDisc → unitDisc) (x : unitDisc) : ℝ :=
  AreaDeficit.discDensity (g x) *
    ‖deriv (planeExtension (fun u => (g u : ℂ))) x‖ / AreaDeficit.discDensity x

/-- The hyperbolic chain rule on the universal covering disc. -/
theorem discMapDistortion_comp (g h : unitDisc → unitDisc)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (x : unitDisc) :
    discMapDistortion (h ∘ g) x = discMapDistortion h (g x) * discMapDistortion g x := by
  have hd := planeExtension_deriv_comp (g := fun u => (h u : ℂ)) (h := g) (w := x)
    (((mdifferentiable_subtype_val unitDisc).comp hh) (g x)) (hg x)
  have hx := ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp x.property))
  have hgx := ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp (g x).property))
  unfold discMapDistortion
  simp only [Function.comp_def] at hd ⊢
  rw [hd, norm_mul]
  change AreaDeficit.discDensity (h (g x)) * _ / _ = _
  field_simp [hx, hgx]

@[simp] theorem discMapDistortion_id (x : unitDisc) : discMapDistortion id x = 1 := by
  have he : planeExtension (fun u : unitDisc => (u : ℂ)) =ᶠ[𝓝 (x : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds x.property] with w hw
    exact planeExtension_coe _ (⟨w, hw⟩ : unitDisc)
  have hx := ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp x.property))
  simp [discMapDistortion, he.deriv_eq, hx]

/-- Iterating the chain rule yields the product of distortions along the orbit. -/
theorem PreferredDiscLift.iterate_discMapDistortion
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k n : ℕ) (x : unitDisc) :
    discMapDistortion (liftedDiscIterate L.map k n) x =
      ∏ i ∈ Finset.range n, discMapDistortion (L.map (k + i)) (liftedDiscIterate L.map k i x) := by
  induction n with
  | zero => simp [liftedDiscIterate]
  | succ n ih =>
    rw [liftedDiscIterate, discMapDistortion_comp _ _
      (L.pointed_lifted_iterate k n).1 (L.holomorphic (k + n)), ih, Finset.prod_range_succ]
    exact mul_comm _ _

end MCWDClassification
