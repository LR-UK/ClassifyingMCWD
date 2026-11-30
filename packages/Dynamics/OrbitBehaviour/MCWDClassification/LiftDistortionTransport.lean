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

/-- Hyperbolic distortion is preserved by lifting through universal covers,
as in the cited proof of Theorem 2.4. -/
theorem hyperbolicDistortion_lift_formula (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfac : f ∘ p.projection = q.projection ∘ g) (u : unitDisc) :
    hyperbolicDistortion p q f (p.projection u) =
      AreaDeficit.discDensity (g u) *
        ‖deriv (planeExtension (fun v => (g v : ℂ))) u‖ / AreaDeficit.discDensity u := by
  let x := p.projection u
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
  have hd := (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hxd : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hq0 : q.projection (g u) = f x := by
    simpa only [comp_apply] using (congrFun hfac u).symm
  have hqd : q.projection (g u) ∈ d.source := hq0.symm ▸ hxd
  have hchain := coordinate_deriv_comp p.holomorphic hf hc hd hxc hxd
  have hqp := ((hd _ hqd).mdifferentiableAt (d.open_source.mem_nhds hqd)).comp
    (g u) (q.holomorphic (g u))
  have hlift := planeExtension_deriv_comp (g := d ∘ q.projection) (h := g)
    (w := u) hqp (hg u)
  have heq : (d ∘ q.projection) ∘ g = d ∘ f ∘ p.projection := by
    rw [Function.comp_assoc, ← hfac]
  rw [heq] at hlift
  have hnorm := congrArg norm (hchain.symm.trans hlift)
  rw [norm_mul, norm_mul] at hnorm
  have ha := norm_ne_zero_iff.mpr (p.coordinate_deriv_ne_zero hc hxc)
  have hb := norm_ne_zero_iff.mpr (q.coordinate_deriv_ne_zero hd hqd)
  unfold hyperbolicDistortion
  change q.density d (f x) * ‖deriv (d ∘ f ∘ c.symm) (c x)‖ / p.density c x = _
  rw [← hq0, q.density_eq_fibre hd hqd, p.density_eq_fibre hc hxc]
  unfold DiscCover.fibreDensity
  have hdu := ne_of_gt (AreaDeficit.discDensity_pos (mem_ball_zero_iff.mp u.property))
  have hscaled := congrArg (fun t : ℝ => AreaDeficit.discDensity (g u) * t) hnorm
  dsimp only [x, c, d] at ha hb hscaled ⊢
  field_simp [ha, hb, hdu]
  nlinarith [hscaled]

end MCWDClassification

