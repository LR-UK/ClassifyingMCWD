module
public import MCWDClassification.BolschMovingBoundaryCauchySchwarz
public import MCWDClassification.BolschMovingBoundaryRealIncrement
public import MCWDClassification.BolschAreaIncrementDerivative

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace MCWDClassification

/-- Bolsch's regular-exhaustibility length/area conclusion for the ACTUAL
marked radial cuts of an open plane domain and an arbitrary measurable
length density. Every finite cut has finite energy and one cut has positive
energy; finite total energy is not required. All boundary measurability,
area increments, local integrability and polar Cauchy--Schwarz inputs are
proved above. Selected radii avoid the prescribed null set AND have genuinely
finite boundary length and area density, so no toReal junk values enter the
conclusion. Meromorphic-map energy/positivity and analytic-cut regularity
are separate application obligations. -/
theorem bolsch_weighted_radial_length_area_subsequence {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z ^ 2) ≠ ∞)
    {a : ℝ} (ha : 0 < a)
    (hIa : 0 < ∫ z in connectedComponentIn (G ∩ ball c a) b, (ρ z ^ 2).toReal)
    (N : Set ℝ) (hN : volume N = 0) :
    let length := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r
    let q := fun r : ℝ => TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator
        (fun z => ρ z ^ 2)) c r
    let area := fun r : ℝ => ∫ z in connectedComponentIn (G ∩ ball c r) b, (ρ z ^ 2).toReal
    ∃ r : ℕ → ℝ, (∀ n, a ≤ r n ∧ r n ∉ N ∧ length (r n) < ∞ ∧ q (r n) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun n => (length (r n)).toReal / area (r n)) atTop (𝓝 0) := by
  let length := fun r : ℝ => TauCeti.circleLIntegral
    ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r
  let qEN := fun r : ℝ => TauCeti.circleLIntegral
    ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator
      (fun z => ρ z ^ 2)) c r
  let area := fun r : ℝ => ∫ z in connectedComponentIn (G ∩ ball c r) b, (ρ z ^ 2).toReal
  let L : ℝ → ℝ := fun r => (length r).toReal
  let q : ℝ → ℝ := fun r => (qEN r).toReal
  have hm : Monotone area := bolsch_cut_area_toReal_monotone hG b c (hρ.pow_const 2) hfinite
  have hq : LocallyIntegrable q volume :=
    bolsch_boundary_density_toReal_locallyIntegrable hG b c (hρ.pow_const 2) hfinite
  have hinc (x y : ℝ) (hax : a ≤ x) (hxy : x ≤ y) :
      (∫ t in x..y, q t) ≤ area y - area x :=
    bolsch_actual_boundary_real_area_increment hG b c (hρ.pow_const 2) hfinite
      (ha.le.trans hax) hxy
  have hlen := bolsch_actual_boundary_length_finite_and_sq_le_ae hG b c hρ hfinite
  have hpolar : ∀ᵐ t : ℝ, a ≤ t → (L t) ^ 2 ≤ (2 * Real.pi * t) * q t := by
    filter_upwards [hlen] with t ht hta
    exact ht.2 (ha.le.trans hta)
  have hcs := bolsch_squared_length_derivative_of_increments hm hq ha.le hinc hpolar
  have hNa : ∀ᵐ t : ℝ, t ∉ N := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hN
  have hP : ∀ᵐ t : ℝ, t ∉ N ∧ length t < ∞ ∧ qEN t < ∞ := by
    filter_upwards [hNa, hlen,
      bolsch_boundary_density_ae_lt_top hG b c (hρ.pow_const 2) hfinite] with t htN htL htq
    exact ⟨htN, htL.1, htq⟩
  obtain ⟨r, hr, htop, hratio⟩ := bolsch_length_area_ratio_subsequence hm ha hIa
    (fun _ _ => ENNReal.toReal_nonneg) hcs hP
  exact ⟨r, fun n => ⟨(hr n).1, (hr n).2⟩, htop, hratio⟩

end MCWDClassification
