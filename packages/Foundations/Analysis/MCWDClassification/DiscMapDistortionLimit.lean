module
public import MCWDClassification.DiscDistortionLimit
public import MCWDClassification.LiftDistortionTransport

@[expose] public section
open Set Filter Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The disc subtype embeds punctured neighbourhoods into punctured plane
neighbourhoods, so the plane calculation applies to holomorphic disc maps. -/
theorem discSubtype_tendsto_nhdsNE (a : unitDisc) :
    Tendsto (Subtype.val : unitDisc → ℂ) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  intro heq
  exact hz (Subtype.ext heq)

/-- Distance-limit distortion for a holomorphic map of disc subtypes. -/
theorem tendsto_discMap_distance_ratio {g : unitDisc → unitDisc}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (a : unitDisc) :
    Tendsto (fun z : unitDisc =>
      RiemannDynamics.hyperbolicDistDisk (g a : ℂ) (g z : ℂ) /
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (z : ℂ)) (𝓝[≠] a)
      (𝓝 (AreaDeficit.discDensity (g a) *
        ‖deriv (planeExtension (fun v => (g v : ℂ))) a‖ / AreaDeficit.discDensity a)) := by
  let G : ℂ → ℂ := planeExtension (fun v => (g v : ℂ))
  have hGa : G a = (g a : ℂ) := planeExtension_coe _ a
  have hG : DifferentiableAt ℂ G a :=
    planeExtension_mdifferentiableAt (((mdifferentiable_subtype_val unitDisc).comp hg) a)
  have hmem : G a ∈ Metric.ball (0 : ℂ) 1 := hGa.symm ▸ (g a).property
  have h := (tendsto_disc_distance_ratio a.property hmem hG).comp (discSubtype_tendsto_nhdsNE a)
  change Tendsto (fun z : unitDisc =>
    RiemannDynamics.hyperbolicDistDisk (G a) (G z) /
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (z : ℂ)) (𝓝[≠] a)
      (𝓝 (AreaDeficit.discDensity (G a) * ‖deriv G a‖ / AreaDeficit.discDensity a)) at h
  simpa only [G, planeExtension_coe] using h

end MCWDClassification
