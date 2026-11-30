module
public import MCWDClassification.BolschMovingBoundaryLocalIntegrability

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace MCWDClassification

/-- Tau Ceti circle Cauchy--Schwarz for the EXACT actual relative frontier
of each marked radial cut. The squared boundary weight is identified
pointwise with the boundary restriction of the squared density. -/
theorem bolsch_actual_boundary_circle_sq_le {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (r : ℝ) :
    TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r ^ 2 ≤
    ENNReal.ofReal (2 * Real.pi * r) * TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator
        (fun z => ρ z ^ 2)) c r := by
  classical
  let E := frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G
  have hE : MeasurableSet E := isClosed_frontier.measurableSet.inter hG.measurableSet
  have h := TauCeti.circleLIntegral_sq_le c r
    (((hρ.indicator hE).comp (measurable_circleMap c r)).aemeasurable)
  have heq : (fun z => (E.indicator ρ z) ^ 2) = E.indicator (fun z => ρ z ^ 2) := by
    funext z
    by_cases hz : z ∈ E
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, zero_pow (by decide : 2 ≠ 0)]
  simpa only [heq] using h

/-- Finite cut energies imply a.e. finite actual boundary length and the
finite-real polar Cauchy--Schwarz estimate. Neither finiteness nor the
real inequality is supplied as an assumption of the exhaustion. -/
theorem bolsch_actual_boundary_length_finite_and_sq_le_ae {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z ^ 2) ≠ ∞) :
    ∀ᵐ r : ℝ,
      TauCeti.circleLIntegral
        ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r < ∞ ∧
      (0 ≤ r → (TauCeti.circleLIntegral
        ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r).toReal ^ 2 ≤
      (2 * Real.pi * r) * (TauCeti.circleLIntegral
        ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator
          (fun z => ρ z ^ 2)) c r).toReal) := by
  filter_upwards [bolsch_boundary_density_ae_lt_top hG b c (hρ.pow_const 2) hfinite]
    with r hr
  have h := bolsch_actual_boundary_circle_sq_le hG b c hρ r
  have hn := ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := 2 * Real.pi * r)) hr.ne
  have hL : TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r < ∞ := by
    by_contra hnot
    have heq := eq_top_iff.mpr (not_lt.mp hnot)
    have ht : (∞ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.pi * r) * TauCeti.circleLIntegral
        ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator
          (fun z => ρ z ^ 2)) c r := by simpa [heq] using h
    exact hn (top_le_iff.mp ht)
  refine ⟨hL, fun hr0 => ?_⟩
  have ht := ENNReal.toReal_mono hn h
  have hnonneg : 0 ≤ 2 * Real.pi * r :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hr0
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hnonneg] using ht

end MCWDClassification
