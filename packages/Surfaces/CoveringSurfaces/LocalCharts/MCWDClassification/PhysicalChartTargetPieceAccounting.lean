module
public import MCWDClassification.ActualRelativeMeasurableTargetAccounting
@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- A Borel PHYSICAL target piece subordinate to one genuine local chart
has an actual measurable parameter piece and matching ORIGINAL angular
preimage. Exact 1D accounting uses FULL source fibres; no target partition
or target/source fibre identity is assumed. -/
theorem forwardComponent_physical_chart_target_piece_accounting
    (f : PlaneMeromorphicMap) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : AnalyticOnNhd ℂ e e.source)
    (hei : AnalyticOnNhd ℂ e.symm e.target)
    (haxis : ∀ w ∈ e.source,
      w ∈ f.representative '' frontier (connectedComponentIn
        (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a) ↔ (e w).re = 0)
    (I : Set ℝ) (hI : MeasurableSet I) (hItarget : ∀ v ∈ I,(v : ℂ)*Complex.I ∈ e.target)
    (D : Set ℂ) (hD : MeasurableSet D)
    (hDsub : D ⊆ e.source ∩ (fun w => (e w).im) ⁻¹' I) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
    let T := I ∩ β ⁻¹' D
    let A := Θ ∩ (f.representative ∘ circleMap 0 R) ⁻¹' D
    MeasurableSet T ∧ MeasurableSet A ∧ T ⊆ I ∧
      (∫⁻ θ in A,ENNReal.ofReal |R| * ENNReal.ofReal
        (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap 0 R θ))) =
        ∫⁻ v in T,({p ∈ circleMap 0 R '' Θ | f.representative p = β v}.encard : ℝ≥0∞) *
          ENNReal.ofReal (2 * ‖deriv β v‖ / (1 + ‖β v‖^2)) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
  let T := I ∩ β ⁻¹' D
  let G := circleMap (0 : ℂ) R ⁻¹' (U ∩ f.representative ⁻¹' e.source)
  let h : ℝ → ℝ := fun θ => (e (f.representative (circleMap 0 R θ))).im
  have hβ : ContinuousOn β I := by
    intro v hv
    have hi : ContinuousAt e.symm ((v : ℂ)*Complex.I) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (hItarget v hv))
    exact (hi.comp (f := fun v : ℝ => (v : ℂ)*Complex.I)
      (show ContinuousAt (fun v : ℝ => (v : ℂ)*Complex.I) v by fun_prop)).continuousWithinAt
  have hTm : MeasurableSet T := MCWDClassification.continuousOn_measurable_relative_preimage hI hβ hD
  obtain ⟨hSm,_,haccount⟩ := f.forwardComponent_relative_measurable_target_physical_accounting
    hz n hΩ a hR hcritical e he hei haxis T hTm (fun v hv => hItarget v hv.1)
  have hS : Θ ∩ (G ∩ h ⁻¹' T) = Θ ∩ (f.representative ∘ circleMap 0 R) ⁻¹' D := by
    ext θ
    have hcoord (hθ : θ ∈ Θ) (hsrc : f.representative (circleMap 0 R θ) ∈ e.source) :
        f.representative (circleMap 0 R θ) = β (h θ) := by
      have hax := (haxis _ hsrc).mp ⟨circleMap 0 R θ,hθ.1.1,rfl⟩
      have heq : e (f.representative (circleMap 0 R θ)) = (h θ : ℂ)*Complex.I := by
        apply Complex.ext <;> simp [h,hax]
      exact (e.left_inv hsrc).symm.trans (congrArg e.symm heq)
    constructor
    · rintro ⟨hθ,hG,hT⟩
      refine ⟨hθ,?_⟩
      change f.representative (circleMap 0 R θ) ∈ D
      rw [hcoord hθ hG.2]
      exact hT.2
    · rintro ⟨hθ,hFD⟩
      have hd := hDsub hFD
      refine ⟨hθ,⟨hθ.1.2.1,hd.1⟩,hd.2,?_⟩
      change β (h θ) ∈ D
      rw [← hcoord hθ hd.1]
      exact hFD
  exact ⟨hTm,hS ▸ hSm,inter_subset_left,hS ▸ haccount⟩

end WanderingDynamics.PlaneMeromorphicMap
