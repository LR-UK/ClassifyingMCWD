module
public import MCWDClassification.Section5UnpointedBoundaryNull
public import MCWDClassification.Section5PreferredCoordinateBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Inner disc-valued functions have half-plane height tending to zero at
almost every angle, without a centring condition on the function. -/
theorem inner_disc_map_ae_halfPlane_height_zero
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmap : MapsTo f (ball (0 : ℂ) 1) (ball 0 1))
    (hinner : ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto
      (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ)) radialApproach (𝓝 w))
    (a : Circle) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r : Ico (0 : ℝ) 1 => (boundaryCayley a (f ((r : ℂ) * circleMap 0 1 θ))).im)
      radialApproach (𝓝 0) := by
  have havoid := disc_valued_map_radial_limits_avoid_boundary_point_ae
    f hf hmap (show ‖(a : ℂ)‖ = 1 by simp)
  filter_upwards [hinner, havoid] with θ hθ hθavoid
  obtain ⟨w, hw, ht⟩ := hθ
  let b : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  exact boundaryCayley_im_tendsto_zero a _ b (hθavoid w ht) ht

/-- Normalised strip heights of arbitrary inner disc functions have radial
limits zero or one. Avoidance of the two strip endpoints is proved from
boundary-value nullness, including in arbitrary cover coordinates. -/
theorem inner_disc_map_ae_strip_height_zero_or_one
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmap : MapsTo f (ball (0 : ℂ) 1) (ball 0 1))
    (hinner : ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto
      (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ)) radialApproach (𝓝 w))
    (a b : Circle) (hab : a ≠ b) :
    ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r : Ico (0 : ℝ) 1 =>
        (boundaryStrip a (boundaryCayley a (b : ℂ)).re
          (f ((r : ℂ) * circleMap 0 1 θ))).im / Real.pi)
      radialApproach (𝓝 c) := by
  have havoid (ξ : Circle) := disc_valued_map_radial_limits_avoid_boundary_point_ae
    f hf hmap (show ‖(ξ : ℂ)‖ = 1 by simp)
  filter_upwards [hinner, havoid a, havoid b] with θ hθ hθa hθb
  obtain ⟨w, hw, ht⟩ := hθ
  let q : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hqa : (q : ℂ) ≠ (a : ℂ) := hθa w ht
  have hba : (b : ℂ) ≠ (a : ℂ) := fun he => hab (Subtype.ext he.symm)
  have hsecond : boundaryCayley a (q : ℂ) -
      ((boundaryCayley a (b : ℂ)).re : ℂ) ≠ 0 := by
    intro he
    have heq : boundaryCayley a (q : ℂ) = boundaryCayley a (b : ℂ) := by
      have hbreal : ((boundaryCayley a (b : ℂ)).re : ℂ) = boundaryCayley a (b : ℂ) := by
        apply Complex.ext <;> simp [prop52_boundaryCayley_boundary_im_zero]
      exact (sub_eq_zero.mp he).trans hbreal
    exact hθb w ht (boundaryCayley_injective_off_pole a hqa hba heq)
  let c : ℝ := if (boundaryCayley a (b : ℂ)).re < (boundaryCayley a (q : ℂ)).re
    then 0 else 1
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]; split_ifs <;> simp
  · apply boundaryStrip_normalized_im_tendsto a _ _ q hqa hsecond ht
    exact Eventually.of_forall (fun r => hmap (discRadiusPoint (circleMap 0 1 θ) (by simp) r).property)

end MCWDClassification
