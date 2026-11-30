module
public import MCWDClassification.BolschMovingBoundaryMeasurability
public import MCWDClassification.BolschMovingCutAnnulusInclusion
public import MCWDClassification.BolschAnnularPolarFormula

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace MCWDClassification

/-- The EXACT actual moving relative-boundary circle integral is measurable
in radius. This follows from the fixed measurable plane weight and the
pointwise circle identity proved above. -/
theorem bolsch_actual_boundary_circle_integral_measurable {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable (fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r) := by
  have hm := bolsch_measurable_circleLIntegral
    (bolsch_actual_boundary_weight_measurable hG b c hρ) c
  simp_rw [bolsch_actual_boundary_weight_circle_integral] at hm
  exact hm

/-- Bolsch's actual moving-boundary area-increment inequality, before
conversion to finite real integrals. The exact relative-frontier weight is
used, and the RHS is the actual increment of marked cut domains. The only
integration input is the already existing arbitrary-weight polar Fubini. -/
theorem bolsch_actual_boundary_annular_area_increment {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    {a s : ℝ} (ha : 0 ≤ a) :
    (∫⁻ r in Ioo a s, TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r) ≤
    ∫⁻ z in connectedComponentIn (G ∩ ball c s) b \
      connectedComponentIn (G ∩ ball c a) b, ρ z := by
  let E := {z : ℂ | z ∈ frontier
    (connectedComponentIn (G ∩ ball c (dist z c)) b) ∩ G}
  have hE : MeasurableSet E := by
    have hf : Continuous (fun z : ℂ => (dist z c, z)) :=
      (continuous_id.dist continuous_const).prodMk continuous_id
    have hs := (bolsch_radial_cut_relative_frontier_graph_measurable hG b c).preimage
      hf.measurable
    exact hs
  have hρE : Measurable (E.indicator ρ) := hρ.indicator hE
  calc
    _ = ∫⁻ r in Ioo a s, TauCeti.circleLIntegral (E.indicator ρ) c r := by
      apply lintegral_congr
      intro r
      exact (bolsch_actual_boundary_weight_circle_integral G b c ρ r).symm
    _ = ∫⁻ z in {z : ℂ | a < dist z c ∧ dist z c < s}, E.indicator ρ z :=
      bolsch_annular_polar_formula hρE c ha
    _ = ∫⁻ z in E ∩ {z : ℂ | a < dist z c ∧ dist z c < s}, ρ z := by
      rw [lintegral_indicator hE, Measure.restrict_restrict hE]
    _ ≤ _ := lintegral_mono_set (fun z hz =>
      bolsch_boundary_annular_weight_support hG b c a s ⟨hz.2, hz.1⟩)

end MCWDClassification
