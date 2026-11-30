module
public import TauCeti.MeasureTheory.Integral.CircleLIntegral

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace MCWDClassification

/-- Restricting a plane weight to an annulus restricts its circle integral
to the same radius interval. Nonpositive radii use Tau Ceti's zero convention. -/
theorem bolsch_circleLIntegral_annular_indicator
    (ρ : ℂ → ℝ≥0∞) (c : ℂ) (a b r : ℝ) :
    TauCeti.circleLIntegral ({z : ℂ | a < dist z c ∧ dist z c < b}.indicator ρ) c r =
      (Ioo a b).indicator (fun t => TauCeti.circleLIntegral ρ c t) r := by
  classical
  by_cases hr : r ∈ Ioo a b
  · rw [indicator_of_mem hr]
    apply TauCeti.circleLIntegral_congr
    intro _ z hz
    have hd : dist z c = r := mem_sphere.mp hz
    have hzA : z ∈ {z : ℂ | a < dist z c ∧ dist z c < b} := by
      simpa only [mem_ofPred_eq, hd, mem_Ioo] using hr
    exact indicator_of_mem hzA ρ
  · rw [indicator_of_notMem hr]
    calc
      _ = TauCeti.circleLIntegral (fun _ => 0) c r := by
        apply TauCeti.circleLIntegral_congr
        intro _ z hz
        have hd : dist z c = r := mem_sphere.mp hz
        have hzA : z ∉ {z : ℂ | a < dist z c ∧ dist z c < b} := by
          simpa only [mem_ofPred_eq, hd, mem_Ioo] using hr
        exact indicator_of_notMem hzA ρ
      _ = 0 := by simp

/-- Annular polar Fubini, directly derived from the COMPLETE existing Tau
Ceti arbitrary-weight theorem. No finite-area or analytic hypothesis is
required; this is the restricted-radius form needed by Bolsch's increments. -/
theorem bolsch_annular_polar_formula {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (c : ℂ) {a b : ℝ} (ha : 0 ≤ a) :
    (∫⁻ r in Ioo a b, TauCeti.circleLIntegral ρ c r) =
      ∫⁻ z in {z : ℂ | a < dist z c ∧ dist z c < b}, ρ z := by
  have hA : MeasurableSet {z : ℂ | a < dist z c ∧ dist z c < b} :=
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).measurableSet
  have h := TauCeti.lintegral_circleLIntegral_eq_lintegral (hρ.indicator hA) c
  simp_rw [bolsch_circleLIntegral_annular_indicator] at h
  rw [lintegral_indicator hA, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo] at h
  have hInt : Ioo a b ∩ Ioi (0 : ℝ) = Ioo a b :=
    inter_eq_left.mpr (fun _ hx => ha.trans_lt hx.1)
  rw [hInt] at h
  exact h

end MCWDClassification
