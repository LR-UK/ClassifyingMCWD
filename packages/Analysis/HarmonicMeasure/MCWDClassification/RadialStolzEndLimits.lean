module
public import MCWDClassification.EndFilterConvergence
public import MCWDClassification.StolzRadialDistance

@[expose] public section
open Set Metric Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Approach to the endpoint of a radius, from radii in [0,1). -/
def radialApproach : Filter (Ico (0 : ℝ) 1) := comap Subtype.val (𝓝 1)

/-- Approach to ζ through the disc within a fixed Stolz bound. -/
def stolzApproach (ζ : ℂ) (C : ℝ) : Filter unitDisc :=
  comap Subtype.val (𝓝 ζ) ⊓ 𝓟 {z | ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖)}

def discRadius (z : unitDisc) : Ico (0 : ℝ) 1 :=
  ⟨‖(z : ℂ)‖, norm_nonneg _, mem_ball_zero_iff.mp z.property⟩

def discRadiusPoint (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r : Ico (0 : ℝ) 1) : unitDisc :=
  ⟨(r.val : ℂ) * ζ, by
    apply mem_ball_zero_iff.mpr
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg r.property.1, hζ, mul_one] using r.property.2⟩

/-- Along a Stolz approach, the comparison radii tend to one. -/
theorem tendsto_discRadius_stolz (ζ : ℂ) (hζ : ‖ζ‖ = 1) (C : ℝ) :
    Tendsto discRadius (stolzApproach ζ C) radialApproach := by
  apply tendsto_comap_iff.mpr
  change Tendsto (fun z : unitDisc => ‖(z : ℂ)‖) (stolzApproach ζ C) (𝓝 1)
  have hv : Tendsto (Subtype.val : unitDisc → ℂ) (stolzApproach ζ C) (𝓝 ζ) :=
    tendsto_comap.mono_left inf_le_left
  simpa only [hζ, Function.comp_def] using (continuous_norm.tendsto ζ).comp hv

/-- Radial end convergence implies unrestricted convergence to the same
end within every fixed Stolz region, following the paper's distance argument. -/
theorem radial_end_limit_implies_stolz_end_limit
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) (e : SurfaceEnd M)
    (hrad : SurfaceEnd.TendsToEndAlong
      (fun r => p.projection (discRadiusPoint ζ hζ r)) radialApproach e)
    (C : ℝ) (hC : 0 ≤ C) :
    SurfaceEnd.TendsToEndAlong p.projection (stolzApproach ζ C) e := by
  have hr := hrad.comp (tendsto_discRadius_stolz ζ hζ C)
  apply hr.of_bounded_cover_distance p (2 * Real.arsinh (C + 1))
    (mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (by linarith)))
  have hs : ∀ᶠ z : unitDisc in stolzApproach ζ C,
      ‖(z : ℂ) - ζ‖ ≤ C * (1 - ‖(z : ℂ)‖) :=
    (eventually_principal.mpr (fun _ hz => hz)).filter_mono inf_le_right
  filter_upwards [hs] with z hz
  change coverDistance p (p.projection (discRadialPoint ζ hζ z)) (p.projection z) ≤ _
  apply (coverDistance_le p (discRadialPoint ζ hζ z) z).trans
  rw [RiemannDynamics.hyperbolicDistDisk_comm]
  exact disc_distance_to_radialPoint_le ζ hζ z C hC hz

end MCWDClassification
