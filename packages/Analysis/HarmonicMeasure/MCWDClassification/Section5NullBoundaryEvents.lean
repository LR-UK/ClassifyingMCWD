module
public import MCWDClassification.Section5IntrinsicEndIndicator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
open Set Metric Filter Function Complex RiemannDynamics AreaDeficit.Surfaces MeasureTheory
open WanderingDynamics.Paper
open scoped Topology Manifold ContDiff ENNReal Real Pointwise
namespace MCWDClassification

/-- A full-angular-measure assertion also holds at almost every real angle.
The assertion need not define a measurable set. -/
theorem ae_angle_of_ae_angularHarmonicMeasure_any (P : ℂ → Prop)
    (h : ∀ᵐ ζ : ℂ ∂unitDiscAngularHarmonicMeasure, P ζ) :
    ∀ᵐ θ : ℝ, P (circleMap 0 1 θ) := by
  rw [angularHarmonicMeasure_eq_map_interval,
    Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at h
  have hr := ae_of_ae_map (continuous_circleMap 0 1).measurable.aemeasurable h
  let S : Set ℝ := {θ | ¬ P (circleMap 0 1 θ)}
  have hs : volume (S ∩ Ioc (0 : ℝ) (0 + 2 * π)) = 0 := by
    have hz : (volume.restrict (Ioc (0 : ℝ) (0 + 2 * π))) S = 0 := by
      simpa only [ae_iff, S, zero_add] using hr
    exact Measure.measure_inter_eq_zero_of_restrict hz
  have hinv : ∀ g : AddSubgroup.zmultiples (2 * π), g +ᵥ S = S := by
    intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ¬ P (circleMap 0 1 (g +ᵥ y))
      rwa [(periodic_circleMap 0 1).map_vadd_zmultiples]
    · intro hx
      refine ⟨(-g) +ᵥ x, ?_, ?_⟩
      · change ¬ P (circleMap 0 1 ((-g) +ᵥ x))
        rwa [(periodic_circleMap 0 1).map_vadd_zmultiples]
      · simp
  have hzero := (isAddFundamentalDomain_Ioc (by positivity : 0 < 2 * π) 0).measure_zero_of_invariant S hinv hs
  simpa only [ae_iff, S] using hzero

/-- Every Poisson density is positive at almost every angular boundary point. -/
theorem ae_discPoissonKernel_ne_zero (a : unitDisc) :
    ∀ᵐ ζ : ℂ ∂unitDiscAngularHarmonicMeasure,
      ENNReal.ofReal (poissonKernel 0 (a : ℂ) ζ) ≠ 0 := by
  apply ae_angularHarmonicMeasure_of_ae_angle_any
  apply Eventually.of_forall
  intro θ
  have ha : ‖(a : ℂ)‖ < 1 := mem_ball_zero_iff.mp a.property
  have hsq : ‖(a : ℂ)‖ ^ 2 < 1 := by nlinarith [norm_nonneg (a : ℂ)]
  have hd : 0 < ‖circleMap 0 1 θ - (a : ℂ)‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (TJK.Harmonic.PoissonAux.circleMap_sub_ne_zero a.property θ))
  have hp : 0 < poissonKernel 0 (a : ℂ) (circleMap 0 1 θ) := by
    rw [TJK.Harmonic.PoissonAux.poissonKernel_circleMap]
    exact div_pos (sub_pos.mpr hsq) hd
  exact (ENNReal.ofReal_pos.mpr hp).ne'

/-- A boundary event is Poisson-null at one disc point precisely when it is
angular-null. No measurability assumption on the event is required. -/
theorem discPoissonHarmonicMeasure_null_iff_angular
    (a : unitDisc) (S : Set ℂ) :
    discPoissonHarmonicMeasure a S = 0 ↔ unitDiscAngularHarmonicMeasure S = 0 := by
  have hm : AEMeasurable (fun ζ : ℂ => ENNReal.ofReal (poissonKernel 0 (a : ℂ) ζ))
      unitDiscAngularHarmonicMeasure :=
    (ENNReal.continuous_ofReal.measurable.comp (measurable_discPoissonKernel a)).aemeasurable
  have hback : unitDiscAngularHarmonicMeasure ≪ discPoissonHarmonicMeasure a :=
    withDensity_absolutelyContinuous' hm (ae_discPoissonKernel_ne_zero a)
  exact ⟨fun h => hback h,
    fun h => withDensity_absolutelyContinuous unitDiscAngularHarmonicMeasure _ h⟩

/-- A null intersection of end sets is avoided at almost every real angle,
using its harmonic mass at any one disc lift point. -/
theorem DiscCover.ae_avoid_end_intersection_of_mass_zero
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (a : unitDisc) (S T : Set (SurfaceEnd M))
    (hnull : MCWDClassification.DiscCover.endEventMass p a (S ∩ T) = 0) :
    ∀ᵐ θ : ℝ, circleMap 0 1 θ ∉
      MCWDClassification.DiscCover.endLimitDirections p (S ∩ T) := by
  have hz := (discPoissonHarmonicMeasure_null_iff_angular a _).mp hnull
  apply ae_angle_of_ae_angularHarmonicMeasure_any (fun ζ => ζ ∉ endLimitDirections p (S ∩ T))
  rw [ae_iff]
  have he : {ζ : ℂ | ¬¬ ζ ∈ endLimitDirections p (S ∩ T)} =
      endLimitDirections p (S ∩ T) := by
    ext ζ
    exact not_not
  rw [he]
  exact hz

end MCWDClassification
