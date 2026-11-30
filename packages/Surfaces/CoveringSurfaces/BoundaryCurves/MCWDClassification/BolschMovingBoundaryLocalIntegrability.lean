module
public import MCWDClassification.BolschMovingBoundaryAreaIncrement
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace MCWDClassification

/-- Finite area of the actual upper cut bounds the integrated moving
boundary density on every positive radius window. No finite TOTAL area
hypothesis is used. -/
theorem bolsch_boundary_density_lintegral_ne_top {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z) ≠ ∞)
    (R : ℝ) :
    (∫⁻ r in Ioo (0 : ℝ) R, TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r) ≠ ∞ := by
  have hi := bolsch_actual_boundary_annular_area_increment hG b c hρ (s := R) le_rfl
  have hb := hi.trans (lintegral_mono_set sdiff_subset)
  exact ne_top_of_le_ne_top (hfinite R) hb

/-- The finite-real moving boundary density is locally integrable in
radius. Almost-everywhere finiteness, including singular radii, is derived
from the finite cut areas rather than added as an assumption. -/
theorem bolsch_boundary_density_toReal_locallyIntegrable {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z) ≠ ∞) :
    LocallyIntegrable (fun r : ℝ => (TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r).toReal) volume := by
  let q : ℝ → ℝ≥0∞ := fun r => TauCeti.circleLIntegral
    ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r
  have hqm : Measurable q := bolsch_actual_boundary_circle_integral_measurable hG b c hρ
  have hqzero (t : ℝ) (ht : t ≤ 0) : q t = 0 :=
    TauCeti.circleLIntegral_of_nonpos _ c ht
  intro x
  let R : ℝ := |x| + 1
  have hN : (∫⁻ t in Ioo (0 : ℝ) R, q t) ≠ ∞ :=
    bolsch_boundary_density_lintegral_ne_top hG b c hρ hfinite R
  have hind : (Ioo (-R) R).indicator q ≤ (Ioo (0 : ℝ) R).indicator q := by
    intro t
    by_cases ht : t ∈ Ioo (-R) R
    · by_cases htpos : 0 < t
      · have ht' : t ∈ Ioo (0 : ℝ) R := ⟨htpos, ht.2⟩
        simp only [indicator_of_mem ht, indicator_of_mem ht', le_refl]
      · rw [indicator_of_mem ht, hqzero t (le_of_not_gt htpos)]
        exact bot_le
    · rw [indicator_of_notMem ht]
      exact bot_le
  have hle : (∫⁻ t in Ioo (-R) R, q t) ≤ ∫⁻ t in Ioo (0 : ℝ) R, q t := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono hind
  have hleft : (∫⁻ t in Ioo (-R) R, q t) ≠ ∞ := ne_top_of_le_ne_top hN hle
  refine ⟨Ioo (-R) R, Ioo_mem_nhds ?_ ?_, ?_⟩
  · dsimp [R]
    linarith [neg_abs_le x]
  · dsimp [R]
    linarith [le_abs_self x]
  · exact integrable_toReal_of_lintegral_ne_top hqm.aemeasurable.restrict hleft

/-- Actual moving-boundary densities are finite a.e. on the whole radius
line when each finite upper cut has finite area. -/
theorem bolsch_boundary_density_ae_lt_top {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hfinite : ∀ R : ℝ, (∫⁻ z in connectedComponentIn (G ∩ ball c R) b, ρ z) ≠ ∞) :
    ∀ᵐ r : ℝ, TauCeti.circleLIntegral
      ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r < ∞ := by
  let q : ℝ → ℝ≥0∞ := fun r => TauCeti.circleLIntegral
    ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r
  have hqm : Measurable q := bolsch_actual_boundary_circle_integral_measurable hG b c hρ
  have hq (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) → q t < ∞ := by
    apply ae_imp_of_ae_restrict
    exact ae_lt_top' hqm.aemeasurable.restrict
      (bolsch_boundary_density_lintegral_ne_top hG b c hρ hfinite _)
  have hqa : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) → q t < ∞ :=
    ae_all_iff.mpr hq
  filter_upwards [hqa] with t ht
  by_cases htpos : 0 < t
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ht n ⟨htpos, hn.trans (lt_add_one _)⟩
  · change q t < ∞
    rw [show q t = 0 from TauCeti.circleLIntegral_of_nonpos _ c (le_of_not_gt htpos)]
    exact ENNReal.zero_lt_top

end MCWDClassification
