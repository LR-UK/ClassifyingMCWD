module
public import MCWDClassification.HyperbolicGeometry
public import BoundedWanderingDomains.Surfaces.PointedCoveringDiscs

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- The chain-rule identity in the recursive proof of Lemma 2.6:
for a lift fixing zero, its derivative norm equals the surface distortion. -/
theorem pointed_lift_derivative_norm (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hg0 : g discZero = discZero)
    (hfac : f ∘ p.projection = q.projection ∘ g) :
    ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ =
      hyperbolicDistortion p q f (p.projection discZero) := by
  let x := p.projection discZero
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
  have hd := (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hxd : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hq0 : q.projection discZero = f x := by
    simpa only [comp_apply, hg0] using (congrFun hfac discZero).symm
  have hqd : q.projection discZero ∈ d.source := hq0.symm ▸ hxd
  have hchain := coordinate_deriv_comp p.holomorphic hf hc hd hxc hxd
  have hqp := ((hd _ hqd).mdifferentiableAt (d.open_source.mem_nhds hqd)).comp
    discZero (q.holomorphic discZero)
  have hlift := planeExtension_deriv_comp (g := d ∘ q.projection) (h := g)
    (w := discZero) (hg0.symm ▸ hqp) (hg discZero)
  have heq : (d ∘ q.projection) ∘ g = d ∘ f ∘ p.projection := by
    rw [Function.comp_assoc, ← hfac]
  rw [heq, hg0] at hlift
  have hnorm := congrArg norm (hchain.symm.trans hlift)
  rw [norm_mul, norm_mul] at hnorm
  have ha := norm_ne_zero_iff.mpr (p.coordinate_deriv_ne_zero hc hxc)
  have hb := norm_ne_zero_iff.mpr (q.coordinate_deriv_ne_zero hd hqd)
  unfold hyperbolicDistortion
  change _ = q.density d (f x) * ‖deriv (d ∘ f ∘ c.symm) (c x)‖ / p.density c x
  rw [← hq0, q.density_eq_fibre hd hqd, p.density_eq_fibre hc hxc]
  unfold DiscCover.fibreDensity AreaDeficit.discDensity AreaDeficit.discDenom
  simp only [discZero, Complex.normSq_zero, sub_zero, div_one]
  change ‖deriv (planeExtension (fun u => (g u : ℂ))) (discZero : ℂ)‖ = _
  dsimp only [x, c, d, discZero] at ha hb hnorm ⊢
  field_simp [ha, hb]
  nlinarith [hnorm]

end MCWDClassification


