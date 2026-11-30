module
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.LiftDistortion
public import MCWDClassification.DiscSchwarzRigidity
public import BoundedWanderingDomains.Surfaces.LocalCoveringDiscs

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- A holomorphic covering has unit hyperbolic distortion. The inverse
covering lift and Schwarz–Pick give the reverse inequality. -/
theorem hyperbolicDistortion_eq_one_of_covering (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hcover : IsCoveringMap f)
    (x : M) : hyperbolicDistortion p q f x = 1 := by
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨u, hu⟩ := q.surjective (f x)
  obtain ⟨h, hh0, hfac, hh⟩ := exists_holomorphic_lift hf hcover q.holomorphic u x hu.symm
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc := (mdifferentiable_chart (I := 𝓘(ℂ)) x).1
  have hd := (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).1
  have hxc : x ∈ c.source := mem_chart_source ℂ x
  have hxd : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hhc : h u ∈ c.source := hh0.symm ▸ hxc
  have hhd : f (h u) ∈ d.source := hh0.symm ▸ hxd
  have hqd : q.projection u ∈ d.source := hu.symm ▸ hxd
  have hchain := coordinate_deriv_comp hh hf hc hd hhc hhd
  have heq : d ∘ f ∘ h = d ∘ q.projection := by rw [hfac]
  rw [heq, hh0] at hchain
  have hn := congrArg norm hchain
  rw [norm_mul] at hn
  have hs := p.density_schwarz_disc hh hc u hhc
  rw [hh0] at hs
  have hqnorm := norm_pos_iff.mpr (q.coordinate_deriv_ne_zero hd hqd)
  have hid : q.density d (f x) * ‖deriv (planeExtension (d ∘ q.projection)) u‖ =
      AreaDeficit.discDensity u := by
    rw [← hu, q.density_eq_fibre hd hqd]
    exact div_mul_cancel₀ _ (ne_of_gt hqnorm)
  have hp := p.density_pos hc hxc
  have hpositive : 0 < ‖deriv (planeExtension (c ∘ h)) u‖ := by
    have hprod : 0 < ‖deriv (d ∘ f ∘ c.symm) (c x)‖ *
        ‖deriv (planeExtension (c ∘ h)) u‖ := by rw [← hn]; exact hqnorm
    exact (mul_pos_iff.mp hprod).resolve_right (fun H => (norm_nonneg _).not_gt H.1) |>.2
  apply le_antisymm (hyperbolicDistortion_le_one p q hf x)
  change 1 ≤ q.density d (f x) * ‖deriv (d ∘ f ∘ c.symm) (c x)‖ / p.density c x
  apply (le_div_iff₀ hp).2
  rw [hn] at hid
  nlinarith

/-- Equality of surface distortion makes the pointed universal-cover lift
an automorphism. Descent of this factorisation to a covering is separate. -/
theorem exists_automorphic_lift_of_distortion_eq_one (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M)
    (heq : hyperbolicDistortion p q f x = 1) :
    ∃ (p' : DiscCover M) (q' : DiscCover N) (e : unitDisc ≃ₜ unitDisc),
      p'.projection discZero = x ∧ q'.projection discZero = f x ∧
      f ∘ p'.projection = q'.projection ∘ e := by
  obtain ⟨p', hp'⟩ := p.exists_centred x
  obtain ⟨q', hq'⟩ := q.exists_centred (f x)
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  have hbase : q'.projection discZero = f (p'.projection discZero) := by rw [hp', hq']
  obtain ⟨g, hg0, hfac, hg⟩ := exists_holomorphic_lift q'.holomorphic q'.covering
    (hf.comp p'.holomorphic) discZero discZero hbase
  have hnorm : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = 1 := by
    rw [pointed_lift_derivative_norm p' q' hf hg hg0 hfac.symm,
      hyperbolicDistortion_cover_independent p' p q' q, hp', heq]
  obtain ⟨e, he, _⟩ := unitDisc_homeomorph_of_deriv_norm_one hg hg0 hnorm
  exact ⟨p', q', e, hp', hq', he ▸ hfac.symm⟩

/-- At equality the composite with a universal covering is a covering. -/
theorem exists_covering_composite_of_distortion_eq_one (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M)
    (heq : hyperbolicDistortion p q f x = 1) :
    ∃ p' : DiscCover M, p'.projection discZero = x ∧
      IsCoveringMap (f ∘ p'.projection) ∧ Surjective f := by
  obtain ⟨p', q', e, hp', _, hfac⟩ := exists_automorphic_lift_of_distortion_eq_one p q hf x heq
  refine ⟨p', hp', ?_, ?_⟩
  · rw [hfac]
    exact q'.covering.comp_homeomorph e
  · have hs : Surjective (f ∘ p'.projection) := by rw [hfac]; exact q'.surjective.comp e.surjective
    exact hs.of_comp

/-- The surface map is a surjective local homeomorphism at equality.
The full covering assertion still requires the global descent argument. -/
theorem localHomeomorph_surjective_of_distortion_eq_one (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : M)
    (heq : hyperbolicDistortion p q f x = 1) :
    IsLocalHomeomorph f ∧ Surjective f := by
  obtain ⟨p', _, hcomp, hs⟩ := exists_covering_composite_of_distortion_eq_one p q hf x heq
  have hloc : IsLocalHomeomorphOn f (p'.projection '' (Set.univ : Set unitDisc)) :=
    hcomp.isLocalHomeomorph.isLocalHomeomorphOn.of_comp_right
      p'.covering.isLocalHomeomorph.isLocalHomeomorphOn
  rw [Set.image_univ, p'.surjective.range_eq] at hloc
  exact ⟨isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hloc, hs⟩

end MCWDClassification
