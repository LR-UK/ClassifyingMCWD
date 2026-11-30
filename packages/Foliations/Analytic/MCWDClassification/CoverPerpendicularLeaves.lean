module
public import MCWDClassification.CoverLimitAttainment
public import MCWDClassification.CoordinateLeafConnectedness

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Assemble the metric minimum and connected-coordinate statements on a
covering surface. Deck invariance of the imaginary coordinate puts the
whole finite fibre in its limiting coordinate level. -/
theorem coverDistance_eq_level_distance_iff_projected_perpendicular_leaf
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (φ : unitDisc → ℂ)
    (hdeck : ∀ (γ : discDeckGroup p) v, (φ (γ.val.val v)).im = (φ v).im)
    (hmin : ∀ a b : unitDisc,
      (∀ c, (φ c).im = (φ b).im →
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ)) ↔ (φ a).re = (φ b).re)
    (hleaf : ∀ a, levelComponent (fun v => (φ v).re) a = {v | (φ v).re = (φ a).re})
    (a b : unitDisc) :
    coverDistance p (p.projection a) (p.projection b) =
      discInfDist a {v | (φ v).im = (φ b).im} ↔
      p.projection b ∈ p.projection '' levelComponent (fun v => (φ v).re) a := by
  have hfibre : {v | p.projection v = p.projection b} ⊆ {v | (φ v).im = (φ b).im} := by
    intro v hv
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p b v hv.symm
    rw [← hγ]
    exact hdeck γ b
  rw [coverDistance_eq_infDist_iff_fibre_minimiser p a b _ hfibre]
  constructor
  · rintro ⟨v, hv, hm⟩
    have him : (φ v).im = (φ b).im := hfibre hv
    have hr : (φ a).re = (φ v).re := (hmin a v).mp (by
      intro c hc
      exact hm c (hc.trans him))
    refine ⟨v, ?_, hv⟩
    rw [hleaf]
    exact hr.symm
  · rintro ⟨v, hv, hp⟩
    have him : (φ v).im = (φ b).im := hfibre hp
    have hr : (φ v).re = (φ a).re := levelComponent_subset (fun v : unitDisc => (φ v).re) a hv
    refine ⟨v, hp, ?_⟩
    intro c hc
    exact (hmin a v).mpr hr.symm c (hc.trans him.symm)

/-- The projected perpendicular-leaf criterion for the parabolic model. -/
theorem boundaryCayley_coverDistance_eq_iff_perpendicular_leaf
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (q : Circle)
    (hdeck : ∀ (γ : discDeckGroup p) (v : unitDisc),
      (boundaryCayley q (γ.val.val v)).im = (boundaryCayley q v).im)
    (a b : unitDisc) :
    coverDistance p (p.projection a) (p.projection b) =
      discInfDist a {v : unitDisc | (boundaryCayley q v).im = (boundaryCayley q b).im} ↔
      p.projection b ∈ p.projection '' levelComponent (fun v : unitDisc => (boundaryCayley q v).re) a := by
  apply coverDistance_eq_level_distance_iff_projected_perpendicular_leaf p _ hdeck
    ?_ (boundaryCayley_real_levelComponent q) a b
  intro c d
  simpa only [boundaryHalfPlane, Complex.ofReal_zero, sub_zero,
    UpperHalfPlane.mk_im, UpperHalfPlane.mk_re] using boundaryHalfPlane_level_minimiser_iff q 0 c d

/-- The projected perpendicular-leaf criterion for the hyperbolic strip model. -/
theorem boundaryStrip_coverDistance_eq_iff_perpendicular_leaf
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (q : Circle) (x : ℝ)
    (hdeck : ∀ (γ : discDeckGroup p) (v : unitDisc),
      (boundaryStrip q x (γ.val.val v)).im = (boundaryStrip q x v).im)
    (a b : unitDisc) :
    coverDistance p (p.projection a) (p.projection b) =
      discInfDist a {v : unitDisc | (boundaryStrip q x v).im = (boundaryStrip q x b).im} ↔
      p.projection b ∈ p.projection '' levelComponent (fun v : unitDisc => (boundaryStrip q x v).re) a := by
  exact coverDistance_eq_level_distance_iff_projected_perpendicular_leaf p _ hdeck
    (boundaryStrip_level_minimiser_iff q x) (boundaryStrip_real_levelComponent q x) a b

end MCWDClassification

