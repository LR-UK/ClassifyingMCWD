module
public import MCWDClassification.BolschMovingBoundaryAreaIncrement
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace MCWDClassification

/-- The actual marked-cut areas, read as finite real integrals, are monotone
when every finite cut has finite lower integral. Total area may be infinite. -/
theorem bolsch_cut_area_toReal_monotone {G : Set ℂ} (_hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z) ≠ ∞) :
    Monotone (fun r : ℝ => ∫ z in connectedComponentIn (G ∩ ball c r) b, (ρ z).toReal) := by
  intro r s hrs
  exact setIntegral_mono_set
    (integrable_toReal_of_lintegral_ne_top hρ.aemeasurable.restrict (hfinite s))
    (ae_of_all _ (fun _ => ENNReal.toReal_nonneg))
    (bolsch_radial_cut_mono G b c hrs).eventuallySubset

/-- The ACTUAL finite-real moving-boundary area increment, with the exact
relative-frontier density. This is the geometric input to the already
checked monotone-area derivative and length/area subsequence calculus. -/
theorem bolsch_actual_boundary_real_area_increment {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z) ≠ ∞)
    {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) :
    (∫ r in a..s, (TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r).toReal) ≤
      (∫ z in connectedComponentIn (G ∩ ball c s) b, (ρ z).toReal) -
      (∫ z in connectedComponentIn (G ∩ ball c a) b, (ρ z).toReal) := by
  let q : ℝ → ℝ≥0∞ := fun r => TauCeti.circleLIntegral
    ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r
  let D := connectedComponentIn (G ∩ ball c s) b \
    connectedComponentIn (G ∩ ball c a) b
  have hqm : Measurable q := bolsch_actual_boundary_circle_integral_measurable hG b c hρ
  have hi : (∫⁻ r in Ioo a s, q r) ≤ ∫⁻ z in D, ρ z :=
    bolsch_actual_boundary_annular_area_increment hG b c hρ ha
  have hDfinite : (∫⁻ z in D, ρ z) ≠ ∞ :=
    ne_top_of_le_ne_top (hfinite s) (lintegral_mono_set sdiff_subset)
  have hqfinite : (∫⁻ r in Ioo a s, q r) ≠ ∞ := ne_top_of_le_ne_top hDfinite hi
  have hqa := ae_lt_top' hqm.aemeasurable.restrict hqfinite
  have hρa := ae_lt_top' hρ.aemeasurable.restrict hDfinite
  have ht := ENNReal.toReal_mono hDfinite hi
  rw [← integral_toReal hqm.aemeasurable.restrict hqa,
    ← integral_toReal hρ.aemeasurable.restrict hρa] at ht
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le has] at ht
  have hsm : MeasurableSet (connectedComponentIn (G ∩ ball c a) b) :=
    (hG.inter isOpen_ball).connectedComponentIn.measurableSet
  have hir : IntegrableOn (fun z => (ρ z).toReal)
      (connectedComponentIn (G ∩ ball c s) b) :=
    integrable_toReal_of_lintegral_ne_top hρ.aemeasurable.restrict (hfinite s)
  change (∫ r in a..s, (q r).toReal) ≤ ∫ z in D, (ρ z).toReal at ht
  have heq := setIntegral_sdiff hsm hir (bolsch_radial_cut_mono G b c has)
  exact ht.trans_eq heq

end MCWDClassification
