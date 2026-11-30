module
public import MCWDClassification.ClosedDiscLeafDistance
public import MCWDClassification.PointedLimitRigidity

@[expose] public section
open Set Metric Complex AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Equality of distances to source and target sets forces equality in
Schwarz's derivative bound. The source is closed, nonempty and avoids zero. -/
theorem deriv_norm_one_of_disc_set_distance_eq
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg0 : g discZero = discZero)
    (S T : Set unitDisc) (hS : IsClosed S) (hne : S.Nonempty)
    (hzero : discZero ∉ S) (hm : MapsTo g S T)
    (heq : sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' T) =
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' S)) :
    ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = 1 := by
  let G := planeExtension (fun u => (g u : ℂ))
  have hd : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have hG0 : G 0 = 0 := by
    rw [show G 0 = (g discZero : ℂ) from planeExtension_coe _ discZero, hg0]
    rfl
  have hmap : MapsTo G (ball (0 : ℂ) 1) (closedBall (G 0) 1) := by
    intro z hz
    rw [hG0, show G z = (g ⟨z, hz⟩ : ℂ) from planeExtension_coe _ ⟨z, hz⟩]
    exact ball_subset_closedBall (g ⟨z, hz⟩).property
  have hle : ‖deriv G 0‖ ≤ 1 := by
    simpa only [dslope_same, div_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hd hmap
        (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  apply le_antisymm hle
  by_contra hn
  have hlt : ‖deriv G 0‖ < 1 := lt_of_not_ge hn
  have hstrict := strict_disc_set_distance_of_deriv_norm_lt_one hg hg0 hlt S T hS hne hzero hm
  rw [heq] at hstrict
  exact (lt_irrefl _ hstrict)

/-- The derivative normalisation removes the rotation ambiguity in the
set-distance equality case, as in the author's revised foliation proof. -/
theorem normalized_discMap_eq_id_of_set_distance_eq
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg0 : g discZero = discZero)
    (him : (deriv (planeExtension (fun u => (g u : ℂ))) 0).im = 0)
    (hre : 0 ≤ (deriv (planeExtension (fun u => (g u : ℂ))) 0).re)
    (S T : Set unitDisc) (hS : IsClosed S) (hne : S.Nonempty)
    (hzero : discZero ∉ S) (hm : MapsTo g S T)
    (heq : sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' T) =
      sInf ((fun c : unitDisc => RiemannDynamics.hyperbolicDistDisk 0 c) '' S)) :
    g = id := by
  have hnorm := deriv_norm_one_of_disc_set_distance_eq hg hg0 S T hS hne hzero hm heq
  let G := planeExtension (fun u => (g u : ℂ))
  have hd : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have hG0 : G 0 = 0 := by
    rw [show G 0 = (g discZero : ℂ) from planeExtension_coe _ discZero, hg0]
    rfl
  have hmap : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [show G z = (g ⟨z, hz⟩ : ℂ) from planeExtension_coe _ ⟨z, hz⟩]
    exact (g ⟨z, hz⟩).property
  have hid := pointed_planeMap_eq_id_of_normalized_derivative G hd hmap hG0 him hre hnorm
  funext z
  apply Subtype.ext
  simpa only [G, planeExtension_coe, id_eq] using hid z.property

end MCWDClassification
