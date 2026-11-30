module
public import MCWDClassification.DiscSchwarzRigidity
public import MCWDClassification.HyperbolicGeometry

@[expose] public section
open Set Function Metric Complex AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Strict Schwarz lemma for a pointed disc map with derivative norm below
one. This is the equality-case argument used in the thick part of Theorem 6.1. -/
theorem unitDisc_norm_lt_of_deriv_norm_lt_one {g : unitDisc → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : g discZero = discZero)
    (hdlt : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ < 1)
    (b : unitDisc) (hb : b ≠ discZero) : ‖(g b : ℂ)‖ < ‖(b : ℂ)‖ := by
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
  have hb0 : (b : ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
  have hds : ‖dslope G 0 b‖ ≤ 1 := by
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hd hm b.property
  have hslt : ‖dslope G 0 b‖ < 1 := by
    apply lt_of_le_of_ne hds
    intro heq
    have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm b.property
      (show ‖dslope G 0 b‖ = (1 : ℝ) / 1 by simpa using heq)
    have hevent : G =ᶠ[nhds (0 : ℂ)] (fun u => u * dslope G 0 b) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with u hu
      simpa only [hG0, sub_zero, smul_eq_mul, zero_add] using he hu
    have hder : deriv G 0 = dslope G 0 b := by
      simpa using hevent.deriv_eq
    change ‖deriv G 0‖ < 1 at hdlt
    rw [hder, heq] at hdlt
    exact (lt_irrefl 1 hdlt)
  have hs : ‖dslope G 0 b‖ = ‖(g b : ℂ)‖ / ‖(b : ℂ)‖ := by
    rw [dslope_of_ne _ hb0, slope_def_module]
    simp only [hG0, sub_zero, norm_smul, norm_inv, ← div_eq_inv_mul]
    rw [show G b = (g b : ℂ) from planeExtension_coe _ b]
  rw [hs] at hslt
  simpa only [one_mul] using (div_lt_iff₀ (norm_pos_iff.mpr hb0)).mp hslt

/-- Strict increase of radial hyperbolic distance with Euclidean radius. -/
theorem disc_distance_zero_lt_of_norm_lt (a b : unitDisc)
    (h : ‖(a : ℂ)‖ < ‖(b : ℂ)‖) :
    RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) <
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) := by
  have ha := mem_ball_zero_iff.mp a.property
  have hb := mem_ball_zero_iff.mp b.property
  have hpa : 0 < 1 - ‖(a : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (a : ℂ)]
  have hpb : 0 < 1 - ‖(b : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (b : ℂ)]
  have hs : Real.sqrt (1 - ‖(b : ℂ)‖ ^ 2) ≤ Real.sqrt (1 - ‖(a : ℂ)‖ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (a : ℂ)])
  unfold RiemannDynamics.hyperbolicDistDisk
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul, zero_sub, norm_neg]
  apply mul_lt_mul_of_pos_left (Real.arsinh_lt_arsinh.mpr ?_) (by norm_num)
  exact (div_lt_div_of_pos_right h (Real.sqrt_pos.mpr hpa)).trans_le
    (div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr hpb) hs)

/-- Strict pointed Schwarz--Pick distance inequality. -/
theorem unitDisc_distance_lt_of_deriv_norm_lt_one {g : unitDisc → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : g discZero = discZero)
    (hdlt : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ < 1)
    (b : unitDisc) (hb : b ≠ discZero) :
    RiemannDynamics.hyperbolicDistDisk 0 (g b : ℂ) <
      RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) :=
  disc_distance_zero_lt_of_norm_lt _ _ (unitDisc_norm_lt_of_deriv_norm_lt_one hg hg0 hdlt b hb)

end MCWDClassification

