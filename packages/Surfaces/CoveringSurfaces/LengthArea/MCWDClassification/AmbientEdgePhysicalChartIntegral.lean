module
public import MCWDClassification.AnalyticEmbeddedPhysicalAxisTransition
public import MCWDClassification.SphericalAxisTransitionJacobian
public import MCWDClassification.MeasurablePhysicalChartPreimages
public import Mathlib.MeasureTheory.Function.JacobianOneDim
@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Exact weighted 1D change from an actual embedded analytic ambient edge
to a whole-physical-carrier chart on ANY Borel physical overlap piece.
Curve containment suffices: no original edge chart is assumed to flatten
the whole physical image. Transition regularity, nonzero derivative,
injectivity, BijOn and the factor-two speed Jacobian are all derived. -/
theorem ambient_edge_physical_chart_spherical_integral_compatibility
    {β : ℝ → ℂ} {a b : ℝ} {S D : Set ℂ} (hD : MeasurableSet D)
    (hβ : AnalyticOnNhd ℝ β (Ioo a b)) (hd : ∀ v ∈ Ioo a b,deriv β v ≠ 0)
    (hi : InjOn β (Ioo a b)) (hS : MapsTo β (Ioo a b) S)
    (c : OpenPartialHomeomorph ℂ ℂ)
    (hc : AnalyticOnNhd ℂ c c.source) (hci : AnalyticOnNhd ℂ c.symm c.target)
    (hSc : ∀ z ∈ c.source,z ∈ S ↔ (c z).re = 0)
    (hDsub : D ⊆ (β '' Ioo a b) ∩ c.source) :
    let α : ℝ → ℂ := fun v => c.symm ((v : ℂ)*Complex.I)
    let J₀ := Ioo a b ∩ β ⁻¹' c.source
    let A := Ioo a b ∩ β ⁻¹' D
    let B := {v : ℝ | (v : ℂ)*Complex.I ∈ c.target} ∩ α ⁻¹' D
    let h : ℝ → ℝ := fun v => (c (β v)).im
    IsOpen J₀ ∧ MeasurableSet A ∧ MeasurableSet B ∧ AnalyticOnNhd ℝ h J₀ ∧
      (∀ v ∈ J₀,deriv h v ≠ 0) ∧ InjOn h J₀ ∧ BijOn h A B ∧
      (∀ v ∈ J₀,β v = α (h v)) ∧
      (∀ v ∈ J₀,ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2)) =
        ENNReal.ofReal |deriv h v| * ENNReal.ofReal (2*‖deriv α (h v)‖/(1+‖α (h v)‖^2))) ∧
      ∀ W : ℂ → ℝ≥0∞,
        (∫⁻ v in A,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2))) =
          ∫⁻ u in B,W (α u) * ENNReal.ofReal (2*‖deriv α u‖/(1+‖α u‖^2)) := by
  let α : ℝ → ℂ := fun v => c.symm ((v : ℂ)*Complex.I)
  let J₀ := Ioo a b ∩ β ⁻¹' c.source
  let A := Ioo a b ∩ β ⁻¹' D
  let B := {v : ℝ | (v : ℂ)*Complex.I ∈ c.target} ∩ α ⁻¹' D
  let h : ℝ → ℝ := fun v => (c (β v)).im
  obtain ⟨hJ₀,hh,hhd,hhi,hcoordsRaw⟩ := analytic_embedded_curve_physical_axis_transition
    isOpen_Ioo hβ hd hi hS c hc hSc
  have hcoords (v : ℝ) (hv : v ∈ J₀) :
      β v ∈ c.source ∧ c (β v) = (h v : ℂ)*Complex.I ∧ β v = α (h v) :=
    hcoordsRaw v hv
  have hAJ : A ⊆ J₀ := fun _ hv => ⟨hv.1,(hDsub hv.2).2⟩
  have hAm : MeasurableSet A :=
    continuousOn_measurable_relative_preimage measurableSet_Ioo hβ.continuousOn hD
  have hline : Continuous (fun v : ℝ => (v : ℂ)*Complex.I) := by fun_prop
  have hJm : MeasurableSet {v : ℝ | (v : ℂ)*Complex.I ∈ c.target} :=
    (c.open_target.preimage hline).measurableSet
  have hαc : ContinuousOn α {v : ℝ | (v : ℂ)*Complex.I ∈ c.target} := fun v hv =>
    (analytic_inverse_axis_parameter_at c hci hv).1.continuousAt.continuousWithinAt
  have hBm : MeasurableSet B := continuousOn_measurable_relative_preimage hJm hαc hD
  have hgerm (v : ℝ) (hv : v ∈ J₀) : β =ᶠ[𝓝 v] fun u => α (h u) := by
    filter_upwards [hJ₀.mem_nhds hv] with u hu
    exact (hcoords u hu).2.2
  have hmaps : MapsTo h A B := by
    intro v hv
    have ht : (h v : ℂ)*Complex.I ∈ c.target :=
      (hcoords v (hAJ hv)).2.1 ▸ c.map_source (hcoords v (hAJ hv)).1
    refine ⟨ht,?_⟩
    change α (h v) ∈ D
    rw [← (hcoords v (hAJ hv)).2.2]
    exact hv.2
  have hinj : InjOn h A := hhi.mono hAJ
  have hsurj : SurjOn h A B := by
    intro u hu
    obtain ⟨v,hv,hvβ⟩ := (hDsub hu.2).1
    refine ⟨v,⟨hv,?_⟩,?_⟩
    · change β v ∈ D
      rw [hvβ]
      exact hu.2
    · change (c (β v)).im = u
      rw [hvβ,c.right_inv hu.1]
      simp
  have hbij : BijOn h A B := ⟨hmaps,hinj,hsurj⟩
  have hspeed (v : ℝ) (hv : v ∈ J₀) :
      ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2)) =
        ENNReal.ofReal |deriv h v| * ENNReal.ofReal (2*‖deriv α (h v)‖/(1+‖α (h v)‖^2)) := by
    have ht : (h v : ℂ)*Complex.I ∈ c.target :=
      (hcoords v hv).2.1 ▸ c.map_source (hcoords v hv).1
    exact spherical_axis_speed_eq_abs_transition_deriv_mul
      (analytic_inverse_axis_parameter_at c hci ht).1.differentiableAt
      (hh v hv).differentiableAt (hgerm v hv)
  refine ⟨hJ₀,hAm,hBm,hh,hhd,hhi,hbij,(fun v hv => (hcoords v hv).2.2),hspeed,?_⟩
  intro W
  let g : ℝ → ℝ≥0∞ := fun u => W (α u) * ENNReal.ofReal (2*‖deriv α u‖/(1+‖α u‖^2))
  calc
    (∫⁻ v in A,W (β v) * ENNReal.ofReal (2*‖deriv β v‖/(1+‖β v‖^2))) =
        ∫⁻ v in A,ENNReal.ofReal |deriv h v| * g (h v) := by
      apply setLIntegral_congr_fun hAm
      intro v hv
      dsimp only
      rw [hspeed v (hAJ hv),(hcoords v (hAJ hv)).2.2]
      dsimp only [g]
      ac_rfl
    _ = ∫⁻ u in h '' A,g u :=
      (lintegral_image_eq_lintegral_abs_deriv_mul (f := h) (f' := deriv h) hAm
        (fun v hv => (hh v (hAJ hv)).differentiableAt.hasDerivAt.hasDerivWithinAt) hinj g).symm
    _ = ∫⁻ u in B,g u := congrArg (fun T : Set ℝ => ∫⁻ u in T,g u) hbij.image_eq
end MCWDClassification
