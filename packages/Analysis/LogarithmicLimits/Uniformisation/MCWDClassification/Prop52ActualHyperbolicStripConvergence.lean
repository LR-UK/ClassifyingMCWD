module
public import MCWDClassification.Prop52HyperbolicEndpointLabelling
public import MCWDClassification.Prop52StripParameterConvergence
public import MCWDClassification.Prop52NormalizedStripGeometry
public import MCWDClassification.Prop52NormalizedCoordinatePeriods

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Full strip coordinates for the ACTUAL small deck returns in the
hyperbolic retained-limit branch, constructed from converging endpoint
labels. Full images, local uniform convergence, actual deck translation
and vanishing nonzero late periods are proved. Identification of the limit
with the retained harmonic normalisation and negative PLANE orientation
are separate geometric obligations. -/
theorem prop52_actual_hyperbolic_full_strip_coordinate_convergence
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ a b : ℕ → Circle,
      (∀ n, discBoundaryFixedPoints (γ n).val = {⟨a n, by simp⟩, ⟨b n, by simp⟩}) ∧
      Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 q) ∧
      let f : ℕ → ℂ → ℂ := fun n v =>
        (boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re v -
          boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re 0) /
          ((boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re 0).im : ℂ)
      (∀ n, AnalyticOnNhd ℂ (f n) (ball 0 1) ∧ InjOn (f n) (ball 0 1) ∧ f n 0 = 0 ∧
        ∃ height : ℝ, 0 < height ∧ f n '' ball (0 : ℂ) 1 =
          {w : ℂ | -1 < w.im ∧ w.im < height}) ∧
      TendstoLocallyUniformly (fun n (v : unitDisc) => f n v)
        (fun v : unitDisc =>
          (boundaryStrip p (boundaryCayley p (q : ℂ)).re v -
            boundaryStrip p (boundaryCayley p (q : ℂ)).re 0) /
            ((boundaryStrip p (boundaryCayley p (q : ℂ)).re 0).im : ℂ)) atTop ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, t n ≠ 0 ∧ ∀ v : unitDisc,
          f n ((γ n).val.val v) = f n v + (t n : ℂ) := by
  let pD : ClosedDisc := ⟨p, by simp⟩
  let qD : ClosedDisc := ⟨q, by simp⟩
  have hpqD : pD ≠ qD := fun h => hpq (Subtype.ext (congrArg (fun v : ClosedDisc => (v : ℂ)) h))
  obtain ⟨α, β, hab, hα, hβ, hlate⟩ :=
    A.prop52_exists_actual_hyperbolic_labelled_endpoints hgeom σ hσ pD qD hpqD hfixed γ hne hγ
  have hαfix (n : ℕ) : α n ∈ discBoundaryFixedPoints (γ n).val := by rw [hab n]; exact mem_insert _ _
  have hβfix (n : ℕ) : β n ∈ discBoundaryFixedPoints (γ n).val := by rw [hab n]; exact mem_insert_of_mem _ (mem_singleton _)
  let a (n : ℕ) : Circle := ⟨(α n : ℂ), mem_sphere_zero_iff_norm.mpr (hαfix n).1⟩
  let b (n : ℕ) : Circle := ⟨(β n : ℂ), mem_sphere_zero_iff_norm.mpr (hβfix n).1⟩
  have ha : Tendsto a atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (α n : ℂ)) atTop (𝓝 (p : ℂ))
    exact continuous_subtype_val.continuousAt.tendsto.comp hα
  have hb : Tendsto b atTop (𝓝 q) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => (β n : ℂ)) atTop (𝓝 (q : ℂ))
    exact continuous_subtype_val.continuousAt.tendsto.comp hβ
  refine ⟨a, b, ?_, ha, hb, ?_⟩
  · intro n
    exact hab n
  let f : ℕ → ℂ → ℂ := fun n v =>
    (boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re v -
      boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re 0) /
      ((boundaryStrip (a n) (boundaryCayley (a n) (b n : ℂ)).re 0).im : ℂ)
  have hf (n : ℕ) := prop52_normalized_strip_geometry (a n) (boundaryCayley (a n) (b n : ℂ)).re
  refine ⟨hf, prop52_strip_coordinates_of_boundary_pairs_tendsto ha hb hpq, ?_⟩
  let t (n : ℕ) : ℝ := (f n ((γ n).val.val discZero)).re
  have hlower (n : ℕ) (v : ℂ) (hv : v ∈ ball 0 1) : -1 ≤ (f n v).im := by
    obtain ⟨height, hheight, himage⟩ := (hf n).2.2.2
    have hm : f n v ∈ f n '' ball 0 1 := mem_image_of_mem (f n) hv
    rw [himage] at hm
    exact hm.1.le
  have hγzero : Tendsto (fun n => ((γ n).val.val discZero : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_discAut_eval discZero).continuousAt.tendsto.comp hγ)
    change Tendsto (fun n => ((γ n).val.val discZero : ℂ)) atTop (𝓝 (0 : ℂ)) at h
    exact h
  have hsmall := prop52_normalized_coordinates_tendsto_at_moving_zero f
    (fun n => (hf n).1.differentiableOn) (fun n => (hf n).2.2.1) hlower
    (fun n => ((γ n).val.val discZero : ℂ)) (fun n => ((γ n).val.val discZero).property) hγzero
  refine ⟨t, ?_, ?_⟩
  · simpa only [t, Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hsmall
  · filter_upwards [hlate] with n hn
    have habn : a n ≠ b n := fun h => hn (Subtype.ext (congrArg (fun v : Circle => (v : ℂ)) h))
    have hafix : discAutClosedMap (γ n).val ⟨a n, by simp⟩ = (a n : ℂ) :=
      congrArg (fun v : ClosedDisc => (v : ℂ)) (hαfix n).2
    have hbfix : discAutClosedMap (γ n).val ⟨b n, by simp⟩ = (b n : ℂ) :=
      congrArg (fun v : ClosedDisc => (v : ℂ)) (hβfix n).2
    obtain ⟨s, hsne, hs⟩ := prop52_normalized_strip_deck_translation
      (P.cover (n + A.cutoff)) (γ n) (hne n) (a n) (b n) habn hafix hbfix
    have hts : t n = s := by
      have h : f n ((γ n).val.val discZero) = f n 0 + (s : ℂ) := hs discZero
      have hzero : f n 0 = 0 := (hf n).2.2.1
      rw [hzero, zero_add] at h
      change (f n ((γ n).val.val discZero)).re = s
      simpa only [Complex.ofReal_re] using congrArg Complex.re h
    simpa only [hts] using (show s ≠ 0 ∧ ∀ v : unitDisc,
      f n ((γ n).val.val v) = f n v + (s : ℂ) from ⟨hsne, hs⟩)

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
