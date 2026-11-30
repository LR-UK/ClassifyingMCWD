module
public import ComplexApproximation.Topology.FilledContinua
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Metric Bornology MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- The Euclidean local metric input to Ahlfors §1: a curve of variation at
most L, together with every bounded complementary region it encloses, stays
in the closed L-ball about any of its points. This uses the existing filled
hull comparison and makes no assertion about relative perimeter. -/
theorem filled_curve_subset_closedBall_of_variation
    {γ : ℝ → ℂ} {s : Set ℝ} {a L : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) :
    ComplexApproximation.fill (γ '' s) ⊆ closedBall (γ a) L := by
  have hcurve : γ '' s ⊆ closedBall (γ a) L := by
    rintro z ⟨t,ht,rfl⟩
    have he := (eVariationOn.edist_le γ ht ha).trans hvar
    rw [edist_dist] at he
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp he
  apply ComplexApproximation.fill_subset_of_unbounded_preconnected_complement hcurve
    (TauCeti.isPreconnected_compl_closedBall
      (by rw [Complex.rank_real_complex]; norm_num) _ _)
  intro hc
  have hb : IsBounded (univ : Set ℂ) := by
    simpa only [union_compl_self] using
      (isBounded_closedBall (x := γ a) (r := L)).union hc
  obtain ⟨R,hR,hbound⟩ := hb.exists_pos_norm_le
  have hbad := hbound ((R+1 : ℝ) : ℂ) (mem_univ _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hbad
  linarith

/-- Actual planar area of the filled curve is at most pi*L^2. The estimate
is intentionally coarse: Ahlfors requires a local linear area bound, not the
sharp isoperimetric constant. No Jordan or smoothness premise is needed here. -/
theorem filled_curve_area_le_of_variation
    {γ : ℝ → ℂ} {s : Set ℝ} {a L : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (γ '' s)) ≤ ENNReal.ofReal L ^ 2 * NNReal.pi := by
  exact (measure_mono (filled_curve_subset_closedBall_of_variation ha hL hvar)).trans_eq
    (Complex.volume_closedBall (γ a) L)

/-- A fixed upper scale d turns the preceding actual area bound into the
local linear bound pi*d*L used in Ahlfors §1. Boundary doubling and the global
relative separator theorem are separate unproved applications. -/
theorem filled_curve_area_linear_bound
    {γ : ℝ → ℂ} {s : Set ℝ} {a L d : ℝ} (ha : a ∈ s) (hL : 0 ≤ L)
    (hLd : L ≤ d) (hvar : eVariationOn γ s ≤ ENNReal.ofReal L) :
    volume (ComplexApproximation.fill (γ '' s)) ≤
      ENNReal.ofReal (d * L) * NNReal.pi := by
  apply (filled_curve_area_le_of_variation ha hL hvar).trans
  rw [ENNReal.ofReal_mul (hL.trans hLd), pow_two]
  gcongr

end MCWDClassification
