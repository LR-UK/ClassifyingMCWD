module
public import MCWDClassification.Section5TranslationBoundaryLimits
public import MCWDClassification.Section5PreferredBoundaryNull

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The existing rational Cayley coordinate is injective away from its pole,
including on the circle. This identifies the second strip endpoint. -/
theorem boundaryCayley_injective_off_pole (a : Circle) {z w : ℂ}
    (hz : z ≠ (a : ℂ)) (hw : w ≠ (a : ℂ))
    (h : boundaryCayley a z = boundaryCayley a w) : z = w := by
  have hdz : 1 - (a : ℂ)⁻¹ * z ≠ 0 :=
    fun he => hz ((boundaryCayley_denominator_eq_zero_iff a z).mp he)
  have hdw : 1 - (a : ℂ)⁻¹ * w ≠ 0 :=
    fun he => hw ((boundaryCayley_denominator_eq_zero_iff a w).mp he)
  unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane at h
  have he := (div_eq_div_iff hdz hdw).mp h
  have he' : (2 * Complex.I) * ((a : ℂ)⁻¹ * z) =
      (2 * Complex.I) * ((a : ℂ)⁻¹ * w) := by
    linear_combination he
  have he'' := mul_left_cancel₀ (by simp : (2 : ℂ) * Complex.I ≠ 0) he'
  exact mul_left_cancel₀ (inv_ne_zero (Circle.coe_ne_zero a)) he''

/-- The actual preferred limit coordinates of a thin proper system have
half-plane harmonic height tending to zero almost everywhere. Both innerness
and avoidance of the coordinate pole are already proved, not hypotheses. -/
theorem PreferredDiscLift.ae_preferred_halfPlane_height_zero
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hGzero : ∀ k, G k 0 = 0)
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (a : Circle) (k : ℕ) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r : Ico (0 : ℝ) 1 => (boundaryCayley a (G k ((r : ℂ) * circleMap 0 1 θ))).im)
      radialApproach (𝓝 0) := by
  have havoid := bounded_disc_map_radial_limits_avoid_boundary_point_ae
    (G k) (hGhol k) (fun x hx => (mem_ball_zero_iff.mp (hGmap k hx)).le)
    (hGzero k) (show ‖(a : ℂ)‖ = 1 by simp)
  filter_upwards [P.ae_unimodular_radial_limits_of_preferred_limits
    hF hthin hp G hGhol hGmap hcompat hTail k, havoid] with θ hθ hθavoid
  obtain ⟨w, hw, ht⟩ := hθ
  let b : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  exact boundaryCayley_im_tendsto_zero a _ b (hθavoid w ht) ht

/-- For the same actual preferred limits, the strip harmonic height has
radial limits zero or one almost everywhere. The two exceptional fixed
endpoints are null by the previously checked boundary-value theorem. -/
theorem PreferredDiscLift.ae_preferred_strip_height_zero_or_one
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hGzero : ∀ k, G k 0 = 0)
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (a b : Circle) (hab : a ≠ b) (k : ℕ) :
    ∀ᵐ θ : ℝ, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ Tendsto
      (fun r : Ico (0 : ℝ) 1 =>
        (boundaryStrip a (boundaryCayley a (b : ℂ)).re
          (G k ((r : ℂ) * circleMap 0 1 θ))).im / Real.pi)
      radialApproach (𝓝 c) := by
  have havoid (ξ : Circle) := bounded_disc_map_radial_limits_avoid_boundary_point_ae
    (G k) (hGhol k) (fun x hx => (mem_ball_zero_iff.mp (hGmap k hx)).le)
    (hGzero k) (show ‖(ξ : ℂ)‖ = 1 by simp)
  filter_upwards [P.ae_unimodular_radial_limits_of_preferred_limits
    hF hthin hp G hGhol hGmap hcompat hTail k, havoid a, havoid b]
    with θ hθ hθa hθb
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
    exact Eventually.of_forall (fun r => hGmap k (discRadiusPoint (circleMap 0 1 θ) (by simp) r).property)

end MCWDClassification
