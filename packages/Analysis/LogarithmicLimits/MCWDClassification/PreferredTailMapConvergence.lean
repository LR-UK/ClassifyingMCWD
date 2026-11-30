module
public import MCWDClassification.PreferredTailDerivativeConvergence
public import MCWDClassification.PointedMapsDerivativeRigidity

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Plane-coordinate version of the pointed-map compactness and rigidity argument. -/
theorem pointed_planeMaps_tendsto_id_of_derivative_tendsto_one
    (G : ℕ → ℂ → ℂ)
    (hhol : ∀ n, DifferentiableOn ℂ (G n) (ball (0 : ℂ) 1))
    (hmap : ∀ n, MapsTo (G n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hzero : ∀ n, G n 0 = 0)
    (hder : Tendsto (fun n => deriv (G n) 0) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1) := by
  let g : ℕ → unitDisc → unitDisc := fun n x => ⟨G n x, hmap n x.property⟩
  have hg : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g n) := by
    intro n
    apply (mdifferentiable_subtypeVal_comp_iff unitDisc _).mp
    intro x
    exact ((hhol n).differentiableAt (isOpen_ball.mem_nhds x.property)).mdifferentiableAt.comp x
      (mdifferentiable_subtype_val unitDisc x)
  have hg0 : ∀ n, g n discZero = discZero := by
    intro n
    apply Subtype.ext
    exact hzero n
  have he : ∀ n, EqOn (planeExtension (fun x => (g n x : ℂ))) (G n) (ball (0 : ℂ) 1) := by
    intro n x hx
    exact planeExtension_coe _ (⟨x, hx⟩ : unitDisc)
  have hd : ∀ n, deriv (planeExtension (fun x => (g n x : ℂ))) 0 = deriv (G n) 0 := by
    intro n
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with x hx
    exact he n hx
  have ht := pointed_discMaps_tendsto_id_of_derivative_tendsto_one g hg hg0
    (by simpa only [hd] using hder)
  exact ht.congr he

/-- Lemma 4.1's arbitrary-choice convergence of later-time preferred limits,
under the summability condition for the noncontracting case. The derivative
bound, normal-family argument and Schwarz equality case are all proved. -/
theorem PreferredDiscLift.tail_limit_maps_tendsto_id
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (k : ℕ → ℕ → ℕ) (G : ℕ → ℂ → ℂ)
    (hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k j n) u : ℂ)))
      (G j) atTop (ball (0 : ℂ) 1))
    (hhol : ∀ j, DifferentiableOn ℂ (G j) (ball (0 : ℂ) 1))
    (hmap : ∀ j, MapsTo (G j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hzero : ∀ j, G j 0 = 0) :
    TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1) :=
  pointed_planeMaps_tendsto_id_of_derivative_tendsto_one G hhol hmap hzero
    (L.tail_limit_derivatives_tendsto_one hs k G hlim)

end MCWDClassification
