module
public import MCWDClassification.ActualCircleSupportParameterJacobian
public import MCWDClassification.ActualRelativeCirclePhysicalGerm
public import MCWDClassification.MeasurablePhysicalChartPreimages
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME physical chart accounts for ANY measurable target parameter
piece, not merely an open interval. Relative Borel preimage measurability is
derived from actual continuity on the genuine chart domain; no global
measurability of pole junk, supplied source partition or Jacobian identity
is used. FULL actual original-angle source fibres remain counted. -/
theorem forwardComponent_relative_measurable_target_physical_accounting
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source,
      w ∈ f.representative '' frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a) ↔ (e w).re = 0)
    (I : Set ℝ) (hI : MeasurableSet I) (hItarget : ∀ v ∈ I,(v : ℂ)*Complex.I ∈ e.target) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let G := circleMap (0 : ℂ) R ⁻¹' (U ∩ f.representative ⁻¹' e.source)
    let h : ℝ → ℝ := fun θ => (e (f.representative (circleMap 0 R θ))).im
    let S := Θ ∩ (G ∩ h ⁻¹' I)
    let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
    MeasurableSet S ∧ S ⊆ Θ ∧
      (∫⁻ θ in S,ENNReal.ofReal |R| * ENNReal.ofReal
        (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap 0 R θ))) =
        ∫⁻ v in I,({p ∈ circleMap 0 R '' Θ | f.representative p = β v}.encard : ℝ≥0∞) *
          ENNReal.ofReal (2 * ‖deriv β v‖ / (1 + ‖β v‖^2)) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let G := circleMap (0 : ℂ) R ⁻¹' (U ∩ f.representative ⁻¹' e.source)
  let h : ℝ → ℝ := fun θ => (e (f.representative (circleMap 0 R θ))).im
  let S := Θ ∩ (G ∩ h ⁻¹' I)
  let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
  let J : Set ℝ := {v | (v : ℂ)*Complex.I ∈ e.target}
  have hG : IsOpen G := (f.forwardComponent_target_preimage_isOpen hz n e.open_source).preimage
    (continuous_circleMap 0 R)
  have hUreg (p : ℂ) (hp : p ∈ U) : p ∈ f.regularSet := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp) 0
  have hhcont : ContinuousOn h G := by
    intro θ hθ
    have hfθ := (f.analyticOnNhd_regularSet _ (hUreg _ hθ.1)).continuousAt.comp
      (continuous_circleMap (0 : ℂ) R).continuousAt
    have heθ := e.continuousOn.continuousAt (e.open_source.mem_nhds hθ.2)
    have hcomp : ContinuousAt (fun u : ℝ => e (f.representative (circleMap 0 R u))) θ :=
      heθ.comp (f := fun u : ℝ => f.representative (circleMap 0 R u)) hfθ
    exact (Complex.continuous_im.continuousAt.comp
      (f := fun u : ℝ => e (f.representative (circleMap 0 R u))) hcomp).continuousWithinAt
  have hΘm : MeasurableSet Θ :=
    ((isClosed_frontier.measurableSet.inter (f.forwardComponent_target_preimage_isOpen hz n hΩ).measurableSet).preimage
      (continuous_circleMap (0 : ℂ) R).measurable).inter measurableSet_Ioo
  have hSm : MeasurableSet S := hΘm.inter (MCWDClassification.continuousOn_measurable_relative_preimage hG.measurableSet hhcont hI)
  have hsrc (θ : ℝ) (hθ : θ ∈ S) : f.representative (circleMap 0 R θ) ∈ e.source := hθ.2.1.2
  have haxs (θ : ℝ) (hθ : θ ∈ S) : ∀ᶠ u in 𝓝 θ,(e (f.representative (circleMap 0 R u))).re = 0 :=
    f.forwardComponent_relative_circle_physical_axis_germ hz n hΩ a hR hθ.1.1 e (hsrc θ hθ) haxis
  have haccount := (f.circle_density_measurable_support_physical_accounting 0 hR S hSm
    (fun θ hθ => hθ.1.2) (fun θ hθ => hUreg _ hθ.1.1.2.1)
    (fun θ hθ => hcritical _ hθ.1.1.2.1 (by simp only [norm_circleMap_zero,abs_of_pos hR]))
    e he hei hsrc haxs).2.2
  have hJm : MeasurableSet J :=
    (e.open_target.preimage (show Continuous (fun v : ℝ => (v : ℂ)*Complex.I) by fun_prop)).measurableSet
  have hfibre (v : ℝ) (hv : v ∈ I) :
      {p ∈ circleMap 0 R '' S | f.representative p = β v} =
      {p ∈ circleMap 0 R '' Θ | f.representative p = β v} := by
    ext p
    constructor
    · rintro ⟨⟨θ,hθ,rfl⟩,hp⟩
      exact ⟨⟨θ,hθ.1,rfl⟩,hp⟩
    · rintro ⟨⟨θ,hθ,rfl⟩,hp⟩
      have htgt := hItarget v hv
      have hcoord : e (f.representative (circleMap 0 R θ)) = (v : ℂ)*Complex.I := by
        rw [hp]
        exact e.right_inv htgt
      have hh : h θ = v := by simpa only [h,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero] using congrArg Complex.im hcoord
      refine ⟨⟨θ,⟨hθ,⟨hθ.1.2.1,?_⟩,?_⟩,rfl⟩,hp⟩
      · change f.representative (circleMap 0 R θ) ∈ e.source
        rw [hp]
        exact e.map_target htgt
      · change h θ ∈ I
        rw [hh]
        exact hv
  have hempty (v : ℝ) (hvJ : v ∈ J) (hvI : v ∉ I) :
      {p ∈ circleMap 0 R '' S | f.representative p = β v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨θ,hθ,rfl⟩,hp⟩
    have hcoord : e (f.representative (circleMap 0 R θ)) = (v : ℂ)*Complex.I := by
      rw [hp]
      exact e.right_inv hvJ
    have hh : h θ = v := by simpa only [h,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero] using congrArg Complex.im hcoord
    exact hvI (hh ▸ hθ.2.2)
  refine ⟨hSm,inter_subset_left,haccount.trans ?_⟩
  rw [← lintegral_indicator hJm,← lintegral_indicator hI]
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ I
  · have hvJ : v ∈ J := hItarget v hv
    rw [indicator_of_mem hvJ,indicator_of_mem hv,hfibre v hv]
  · rw [indicator_of_notMem hv]
    by_cases hvJ : v ∈ J
    · rw [indicator_of_mem hvJ,hempty v hvJ hv,encard_empty,ENat.toENNReal_zero,zero_mul]
    · rw [indicator_of_notMem hvJ]

end WanderingDynamics.PlaneMeromorphicMap
