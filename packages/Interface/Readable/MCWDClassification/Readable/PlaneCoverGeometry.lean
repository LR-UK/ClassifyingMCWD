module
public import MCWDClassification.Readable.IntroductionData
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.InjectivityCoverIndependence

@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators

namespace MCWDClassificationPalomar.Implementation
open AreaDeficit.Surfaces
open MCWDClassification

structure PlaneDiscCover (U : Opens ℂ) where
  map : ℂ → ℂ
  holomorphic : DifferentiableOn ℂ map (Metric.ball 0 1)
  mapsTo : MapsTo map (Metric.ball 0 1) U
  covering : IsCoveringMap (fun a : Metric.ball (0 : ℂ) 1 =>
    (⟨map a, mapsTo a.property⟩ : U))
  surjective : Surjective (fun a : Metric.ball (0 : ℂ) 1 =>
    (⟨map a, mapsTo a.property⟩ : U))

def toSurfaceCover {U : Opens ℂ} (p : PlaneDiscCover U) : DiscCover U where
  projection a := ⟨p.map a, p.mapsTo a.property⟩
  holomorphic a := by
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun a : unitDisc => p.map a) a :=
      mdifferentiableAt_subtype_iff.mpr
        ((p.holomorphic a a.property).differentiableAt
          (Metric.isOpen_ball.mem_nhds a.property)).mdifferentiableAt
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (fun a : unitDisc => (⟨p.map a, p.mapsTo a.property⟩ : U)) univ a).mp h
  covering := p.covering
  surjective := p.surjective

def fromSurfaceCover {U : Opens ℂ} (p : DiscCover U) : PlaneDiscCover U := by
  let f : ℂ → ℂ := planeExtension (fun a => (p.projection a : ℂ))
  have hm : MapsTo f (Metric.ball 0 1) U := by
    intro a ha
    change f (⟨a,ha⟩ : unitDisc) ∈ U
    rw [show f (⟨a,ha⟩ : unitDisc) = (p.projection ⟨a,ha⟩ : ℂ) from planeExtension_coe _ _]
    exact (p.projection ⟨a,ha⟩).property
  have he : (fun a : unitDisc => (⟨f a,hm a.property⟩ : U)) = p.projection := by
    funext a
    apply Subtype.ext
    change planeExtension (fun b => (p.projection b : ℂ)) a = (p.projection a : ℂ)
    exact planeExtension_coe _ _
  refine ⟨f, planeExtension_differentiableOn
    ((mdifferentiable_subtype_val U).comp p.holomorphic),hm,?_,?_⟩
  · change IsCoveringMap (fun a : unitDisc => (⟨f a,hm a.property⟩ : U))
    rw [he]
    exact p.covering
  · change Surjective (fun a : unitDisc => (⟨f a,hm a.property⟩ : U))
    rw [he]
    exact p.surjective

theorem hyperbolicDistance_eq {U : Opens ℂ} (p : DiscCover U) (z w : U) :
    hyperbolicDistance U z w = coverDistance p z w := by
  have inner (q : PlaneDiscCover U) :
      sInf {d : ℝ | ∃ a b : Metric.ball (0 : ℂ) 1,
        q.map a = (z : ℂ) ∧ q.map b = (w : ℂ) ∧
        d = 2 * Real.arsinh
          (‖(a : ℂ)-b‖ / Real.sqrt ((1-‖(a : ℂ)‖^2)*(1-‖(b : ℂ)‖^2)))} =
      coverDistance (toSurfaceCover q) z w := by
    unfold coverDistance
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, toSurfaceCover,
      RiemannDynamics.hyperbolicDistDisk]
    rfl
  have values : {r : ℝ | ∃ f : ℂ → ℂ, IsPlaneDiscCover (U : Set ℂ) f ∧
      r = sInf {d : ℝ | ∃ a b : Metric.ball (0 : ℂ) 1,
        f a = (z : ℂ) ∧ f b = (w : ℂ) ∧
        d = 2 * Real.arsinh
          (‖(a : ℂ)-b‖ / Real.sqrt ((1-‖(a : ℂ)‖^2)*(1-‖(b : ℂ)‖^2)))}} =
      {coverDistance p z w} := by
    ext r
    constructor
    · rintro ⟨f, ⟨_hU, hhol, hm, hc, hs⟩, hr⟩
      let q : PlaneDiscCover U := ⟨f, hhol, hm, hc, hs⟩
      change r = coverDistance p z w
      rw [hr]
      exact (inner q).trans (coverDistance_independent _ _ _ _)
    · intro hr
      refine ⟨(fromSurfaceCover p).map,
        ⟨U.isOpen, (fromSurfaceCover p).holomorphic,
          (fromSurfaceCover p).mapsTo, (fromSurfaceCover p).covering,
          (fromSurfaceCover p).surjective⟩, ?_⟩
      rw [inner,coverDistance_independent _ p]
      exact hr
  unfold hyperbolicDistance
  rw [values,csInf_singleton]

theorem cover_density_eq_raw {U : Opens ℂ} (p : DiscCover U)
    (q : PlaneDiscCover U) (a : unitDisc) :
    p.density (chartAt ℂ ((toSurfaceCover q).projection a)) ((toSurfaceCover q).projection a) =
      (2 / (1-‖(a : ℂ)‖^2)) / ‖deriv q.map a‖ := by
  let z := (toSurfaceCover q).projection a
  let c := chartAt ℂ z
  have hc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) c c.source :=
    (mdifferentiable_chart (I := 𝓘(ℂ)) z).1
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have he : planeExtension (c ∘ (toSurfaceCover q).projection) =ᶠ[𝓝 (a : ℂ)] q.map := by
    filter_upwards [Metric.isOpen_ball.mem_nhds a.property] with b hb
    change planeExtension (c ∘ (toSurfaceCover q).projection) (⟨b,hb⟩ : unitDisc) = q.map b
    rw [planeExtension_coe]
    rfl
  rw [p.density_independent (toSurfaceCover q) hc hz,
    (toSurfaceCover q).density_eq_fibre hc hz]
  unfold DiscCover.fibreDensity
  rw [he.deriv_eq]
  simp only [AreaDeficit.discDensity,AreaDeficit.discDenom,Complex.normSq_eq_norm_sq]

theorem hyperbolicDensity_eq {U : Opens ℂ} (p : DiscCover U) (z : U) :
    hyperbolicDensity U z = p.density (chartAt ℂ z) z := by
  have one_value (q : PlaneDiscCover U) (a : unitDisc) (ha : q.map a = (z : ℂ)) :
      (2 / (1-‖(a : ℂ)‖^2)) / ‖deriv q.map a‖ = p.density (chartAt ℂ z) z := by
    have he : (toSurfaceCover q).projection a = z := Subtype.ext ha
    simpa only [he] using (cover_density_eq_raw p q a).symm
  have values : {r : ℝ | ∃ f : ℂ → ℂ, IsPlaneDiscCover (U : Set ℂ) f ∧
      ∃ a : Metric.ball (0 : ℂ) 1, f a = (z : ℂ) ∧
      r = (2 / (1-‖(a : ℂ)‖^2)) / ‖deriv f a‖} =
      {p.density (chartAt ℂ z) z} := by
    ext r
    constructor
    · rintro ⟨f, ⟨_hU, hhol, hm, hc, hs⟩, a, ha, rfl⟩
      exact one_value (⟨f,hhol,hm,hc,hs⟩ : PlaneDiscCover U) a ha
    · intro hr
      obtain ⟨a,ha⟩ := (fromSurfaceCover p).surjective z
      have he : (fromSurfaceCover p).map a = (z : ℂ) := congrArg Subtype.val ha
      exact ⟨(fromSurfaceCover p).map,
        ⟨U.isOpen, (fromSurfaceCover p).holomorphic,
          (fromSurfaceCover p).mapsTo, (fromSurfaceCover p).covering,
          (fromSurfaceCover p).surjective⟩, a, he, hr.trans (one_value _ _ he).symm⟩
  unfold hyperbolicDensity
  rw [values,csInf_singleton]

end MCWDClassificationPalomar.Implementation
