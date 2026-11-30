module
public import MCWDClassification.DiscDistortionEstimate
public import MCWDClassification.DiscDistortionFormula
public import MCWDClassification.LiftDistortionTransport

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Transfer the disc estimate to arbitrary chosen lifts of two surface points. -/
theorem distortion_distance_le_lift (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfac : f ∘ p.projection = q.projection ∘ g) (u v : unitDisc)
    (hu : hyperbolicDistortion p q f (p.projection u) < 1)
    (hv : hyperbolicDistortion p q f (p.projection v) < 1) :
    RiemannDynamics.hyperbolicDistDisk
      (hyperbolicDistortion p q f (p.projection u) : ℂ)
      (hyperbolicDistortion p q f (p.projection v) : ℂ) ≤
        2 * RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ) := by
  let G := planeExtension (fun t => (g t : ℂ))
  have hGd : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp hg)
  have hGm : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro t ht
    rw [show G t = (g ⟨t, ht⟩ : ℂ) from planeExtension_coe _ ⟨t, ht⟩]
    exact (g ⟨t, ht⟩).property
  have he (t : unitDisc) : ‖discDividedDifference G t t‖ =
      hyperbolicDistortion p q f (p.projection t) := by
    rw [norm_discDividedDifference_self G t.property (hGm t.property)]
    rw [show G t = (g t : ℂ) from planeExtension_coe _ t]
    exact (hyperbolicDistortion_lift_formula p q hf hg hfac t).symm
  have hstrictu : ‖discDividedDifference G u u‖ < 1 := by rw [he]; exact hu
  have hstrictv : ‖discDividedDifference G v v‖ < 1 := by rw [he]; exact hv
  simpa only [he] using disc_distortion_distance_bound hGd hGm u.property v.property
    hstrictu hstrictv

/-- The analytic and covering parts of Theorem 2.4, with strictness at the
endpoints explicit. The Schwarz–Pick equality case is still needed to infer
these hypotheses from the manuscript's noncovering assumption. -/
theorem hyperbolicDistortion_distance_bound_of_lt_one (p : DiscCover M) (q : DiscCover N)
    {f : M → N} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x y : M)
    (hx : hyperbolicDistortion p q f x < 1)
    (hy : hyperbolicDistortion p q f y < 1) :
    RiemannDynamics.hyperbolicDistDisk (hyperbolicDistortion p q f x : ℂ)
      (hyperbolicDistortion p q f y : ℂ) ≤ 2 * coverDistance p x y := by
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨v₀, hv₀⟩ := q.surjective (f (p.projection discZero))
  obtain ⟨g, _, hfac, hg⟩ := exists_holomorphic_lift q.holomorphic q.covering
    (hf.comp p.holomorphic) discZero v₀ hv₀
  have hhalf : RiemannDynamics.hyperbolicDistDisk (hyperbolicDistortion p q f x : ℂ)
      (hyperbolicDistortion p q f y : ℂ) / 2 ≤ coverDistance p x y := by
    obtain ⟨a, ha⟩ := p.surjective x
    obtain ⟨b, hb⟩ := p.surjective y
    unfold coverDistance
    apply le_csInf (s := {r : ℝ | ∃ u v : unitDisc,
      p.projection u = x ∧ p.projection v = y ∧
        r = RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ)})
      ⟨_, a, b, ha, hb, rfl⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    have hux : hyperbolicDistortion p q f (p.projection u) < 1 := hu.symm ▸ hx
    have hvy : hyperbolicDistortion p q f (p.projection v) < 1 := hv.symm ▸ hy
    have h := distortion_distance_le_lift p q hf hg hfac.symm u v hux hvy
    rw [hu, hv] at h
    linarith
  linarith

end MCWDClassification
