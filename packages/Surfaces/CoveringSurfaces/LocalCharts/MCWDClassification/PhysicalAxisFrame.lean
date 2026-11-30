module
public import MCWDClassification.AnalyticSphericalUnitPath
public import MCWDClassification.AnalyticAxisParallelBanks
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal unitInterval
namespace MCWDClassification
/-- The actual coordinate data of ONE closed physical edge. This is a data
record; its carrier/analytic properties are stated explicitly in Certifies. -/
structure PhysicalAxisFrame (S : Set ℂ) where
  param : ℝ → S
  lower : ℝ
  upper : ℝ
  ambient : ℝ → ℂ
  axis : OpenPartialHomeomorph ℂ ℂ
  scale : ℝ
  unitPath : Path (param lower : ℂ) (param upper : ℂ)

/-- Original spherical analytic length, with the factor two retained. -/
def PhysicalAxisFrame.length {S : Set ℂ} (F : PhysicalAxisFrame S) : ℝ≥0∞ :=
  ∫⁻ t in Ioo F.lower F.upper,
    ENNReal.ofReal (2*‖deriv F.ambient t‖/(1+‖F.ambient t‖^2))

/-- Explicit certificate supplied by the constructed physical subdivision.
It records the SAME closed/open carrier, endpoints, analytic axes and unit
path. It contains no sheet count, layer budget or Euler conclusion. -/
structure PhysicalAxisFrame.Certifies {S : Set ℂ} (F : PhysicalAxisFrame S)
    (A : Set S) (V : Finset S) : Prop where
  lower_lt_upper : F.lower < F.upper
  param_continuous : ContinuousOn F.param (Icc F.lower F.upper)
  param_injective : InjOn F.param (Icc F.lower F.upper)
  closed_carrier : A = F.param '' Icc F.lower F.upper
  open_carrier : A \ (V : Set S) = F.param '' Ioo F.lower F.upper
  edge_frontier : frontier (A \ (V : Set S)) = {F.param F.lower,F.param F.upper}
  endpoint_ne : F.param F.lower ≠ F.param F.upper
  lower_vertex : F.param F.lower ∈ V
  upper_vertex : F.param F.upper ∈ V
  ambient_analytic : AnalyticOnNhd ℝ F.ambient (Icc F.lower F.upper)
  ambient_deriv_ne : ∀ t ∈ Icc F.lower F.upper,deriv F.ambient t ≠ 0
  ambient_param : ∀ t ∈ Icc F.lower F.upper,F.ambient t = (F.param t : ℂ)
  axis_analytic : AnalyticOnNhd ℂ F.axis F.axis.source
  inverse_analytic : AnalyticOnNhd ℂ F.axis.symm F.axis.target
  scale_ne : F.scale ≠ 0
  axis_target : ∀ t ∈ Icc F.lower F.upper,
    (((F.scale*t : ℝ) : ℂ)*Complex.I) ∈ F.axis.target
  ambient_axis : ∀ t : ℝ,F.ambient t = F.axis.symm (((F.scale*t : ℝ) : ℂ)*Complex.I)
  unit_param : ∀ t : I,F.unitPath t = (F.param (F.lower+(F.upper-F.lower)*(t : ℝ)) : ℂ)
  unit_injective : Injective F.unitPath
  unit_range : range F.unitPath = (fun t => (F.param t : ℂ)) '' Icc F.lower F.upper
  unit_open_range : F.unitPath '' Ioo (0 : I) 1 =
    (fun t => (F.param t : ℂ)) '' Ioo F.lower F.upper
  variation_bound : eVariationOn (fun t => NoWanderingDomains.stereoEmbed (F.unitPath t : OnePoint ℂ)) univ ≤ F.length

/-- The retained ambient analytic length is EXACTLY the original zero-bank
integral used by the moving signed-bank construction. -/
theorem PhysicalAxisFrame.length_eq_zero_bank {S : Set ℂ} {A : Set S} {V : Finset S}
    (F : PhysicalAxisFrame S) (hF : F.Certifies A V) :
    F.length = ∫⁻ t in Ioo F.lower F.upper,ENNReal.ofReal
      (2*‖deriv (inverseAxisBank F.axis F.scale 0) t‖ /
        (1+‖inverseAxisBank F.axis F.scale 0 t‖^2)) := by
  have heq : F.ambient = inverseAxisBank F.axis F.scale 0 := by
    funext t
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add]
      using hF.ambient_axis t
  simp only [PhysicalAxisFrame.length,heq]
end MCWDClassification
