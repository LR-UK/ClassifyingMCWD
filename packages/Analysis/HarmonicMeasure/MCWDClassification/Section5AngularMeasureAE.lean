module
public import MCWDClassification.Section5DiscHarmonicMeasure

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Complex MeasureTheory WanderingDynamics.Paper
open scoped Topology Real ENNReal
noncomputable section
namespace MCWDClassification
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The reused angular parametrization is a Borel embedding of the additive
circle into the complex plane. -/
theorem measurableEmbedding_angularCircleMap : MeasurableEmbedding angularCircleMap := by
  have hi : Injective angularCircleMap := by
    intro a b hab
    apply AddCircle.injective_toCircle (ne_of_gt Real.two_pi_pos)
    apply Subtype.ext
    simpa only [angularCircleMap, fourier_apply, one_zsmul] using hab
  exact (angularCircleMap_continuous.isClosedEmbedding hi).measurableEmbedding

/-- Real-angle full-measure assertions give angular harmonic full-measure
assertions without a measurability hypothesis on the boundary event. The
fundamental-domain measurable equivalence justifies this stronger transport. -/
theorem ae_angularHarmonicMeasure_of_ae_angle_any (P : ℂ → Prop)
    (h : ∀ᵐ θ : ℝ, P (circleMap 0 1 θ)) :
    ∀ᵐ ζ : ℂ ∂unitDiscAngularHarmonicMeasure, P ζ := by
  let E := AddCircle.measurableEquivIoc (2 * π) 0
  have hE : Measure.map E (volume : Measure (AddCircle (2 * π))) =
      Measure.comap (Subtype.val : Ioc (0 : ℝ) (0 + 2 * π) → ℝ) volume :=
    (AddCircle.measurePreserving_equivIoc (T := 2 * π) (a := 0)).map_eq
  have hs : ∀ᵐ θ : Ioc (0 : ℝ) (0 + 2 * π)
      ∂Measure.comap Subtype.val volume, P (circleMap 0 1 (θ : ℝ)) :=
    (ae_restrict_iff_subtype measurableSet_Ioc).mp (ae_restrict_of_ae h)
  rw [← hE] at hs
  have hback := E.measurableEmbedding.ae_map_iff.mp hs
  have hAdd : ∀ᵐ t : AddCircle (2 * π), P (angularCircleMap t) := by
    filter_upwards [hback] with t ht
    have hrep : (((E t : Ioc (0 : ℝ) (0 + 2 * π)) : ℝ) : AddCircle (2 * π)) = t :=
      E.symm_apply_apply t
    rwa [← angularCircleMap_coe_eq_circleMap, hrep] at ht
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hAdd
  have hHaar := (Measure.ae_ennreal_smul_measure_iff (by positivity)).mp hAdd
  exact measurableEmbedding_angularCircleMap.ae_map_iff.mpr hHaar

/-- The Poisson harmonic measure is absolutely continuous with respect to
the established angular measure, so every full-angle event has full measure
at every point of the disc. -/
theorem ae_discPoissonHarmonicMeasure_of_ae_angle (z : AreaDeficit.Surfaces.unitDisc)
    (P : ℂ → Prop) (h : ∀ᵐ θ : ℝ, P (circleMap 0 1 θ)) :
    ∀ᵐ ζ : ℂ ∂discPoissonHarmonicMeasure z, P ζ := by
  apply (ae_angularHarmonicMeasure_of_ae_angle_any P h).filter_mono
  exact (withDensity_absolutelyContinuous _ _).ae_le

/-- Every full-angle boundary event has harmonic measure one, at every
point of the disc. The event itself need not be assumed measurable. -/
theorem discPoissonHarmonicMeasure_eq_one_of_ae_angle (z : AreaDeficit.Surfaces.unitDisc)
    (S : Set ℂ) (h : ∀ᵐ θ : ℝ, circleMap 0 1 θ ∈ S) :
    discPoissonHarmonicMeasure z S = 1 := by
  have hS := ae_discPoissonHarmonicMeasure_of_ae_angle z (fun ζ => ζ ∈ S) h
  calc
    discPoissonHarmonicMeasure z S = discPoissonHarmonicMeasure z univ :=
      measure_congr (hS.mono (fun ζ hζ => by simp [hζ]))
    _ = 1 := discPoissonHarmonicMeasure_univ z

end MCWDClassification
