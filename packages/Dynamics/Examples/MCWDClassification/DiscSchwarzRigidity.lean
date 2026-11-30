module
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Function Metric Complex
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Equality in Schwarz's lemma makes a disc map fixing zero a rotation.
This supplies the analytic equality case for pointed universal-cover lifts. -/
theorem unitDisc_eq_rotation_of_deriv_norm_one {g : unitDisc → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : g discZero = discZero)
    (hnorm : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = 1) :
    ∃ a : ℂ, ∃ ha : ‖a‖ = 1, g = discRotation a ha := by
  let G := planeExtension (fun u => (g u : ℂ))
  have hd : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have hG0 : G 0 = 0 := by
    rw [show G 0 = (g discZero : ℂ) from planeExtension_coe _ discZero, hg0]
    rfl
  have hm : MapsTo G (ball (0 : ℂ) 1) (closedBall (G 0) 1) := by
    intro u hu
    rw [hG0, show G u = (g ⟨u, hu⟩ : ℂ) from planeExtension_coe _ ⟨u, hu⟩]
    exact ball_subset_closedBall (g ⟨u, hu⟩).property
  have hds : ‖dslope G 0 0‖ = (1 : ℝ) / 1 := by
    simpa only [dslope_same, div_one] using hnorm
  have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm
    (mem_ball_self (by norm_num : (0 : ℝ) < 1)) hds
  refine ⟨deriv G 0, hnorm, ?_⟩
  funext u
  apply Subtype.ext
  have hu := he u.property
  rw [show G u = (g u : ℂ) from planeExtension_coe _ u] at hu
  simpa only [hG0, sub_zero, dslope_same, smul_eq_mul, zero_add, discRotation, mul_comm]
    using hu

/-- The equality-case rotation is a homeomorphism of the disc. -/
theorem unitDisc_homeomorph_of_deriv_norm_one {g : unitDisc → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : g discZero = discZero)
    (hnorm : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = 1) :
    ∃ e : unitDisc ≃ₜ unitDisc, g = e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  obtain ⟨a, ha, he⟩ := unitDisc_eq_rotation_of_deriv_norm_one hg hg0 hnorm
  exact ⟨discRotationHomeomorph a ha, he,
    discRotation_holomorphic a⁻¹ (by simp [ha])⟩

end MCWDClassification
