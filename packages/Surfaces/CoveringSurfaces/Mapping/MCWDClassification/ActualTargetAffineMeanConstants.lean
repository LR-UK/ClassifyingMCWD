module
public import MCWDClassification.ActualAffineLabelledEdgeWeights
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification

/-- ONE finite positive coefficient is chosen from the target-cell areas,
fixed target-atlas constants and SAME original per-cut affine intervals,
BEFORE any sourcepiece/radius/valence data. Denominator positivity and
finiteness are derived from the actual original test curves; the finite
maximum is existing bounded-range calculus, not a supplied uniform bound. -/
theorem exists_uniform_target_actual_affine_mean_constant
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A a b : κ → ℝ) (hA : ∀ j,0 < A j) (ha : ∀ j,0 < a j) (hb : ∀ j,0 < b j)
    (ζ d : ι → ℂ) (r : ι → ℝ) (hd : ∀ i,d i ≠ 0) (hr : ∀ i,0 < r i) :
    let D := fun i => affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ
    ∃ h : ℝ,0 < h ∧ (∀ i,0 < D i ∧ D i ≠ ∞) ∧
      ∀ j i,0 < (4*(a j*Real.pi))/A j+b j/(D i).toReal ∧
        (4*(a j*Real.pi))/A j+b j/(D i).toReal ≤ h := by
  let D := fun i => affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ
  have hD (i : ι) : 0 < D i ∧ D i ≠ ∞ := affine_full_interval_trace_pos_finite (ζ i) (d i) (hd i) (hr i)
  let C := fun p : κ × ι => (4*(a p.1*Real.pi))/A p.1+b p.1/(D p.2).toReal
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _),hD,?_⟩
  intro j i
  have hcoef : 0 < (4*(a j*Real.pi))/A j+b j/(D i).toReal := by
    have ha' := ha j
    have hb' := hb j
    have hA' := hA j
    have hD' : 0 < (D i).toReal := ENNReal.toReal_pos (hD i).1.ne' (hD i).2
    positivity
  exact ⟨hcoef,(hB ⟨(j,i),rfl⟩).trans (le_max_right _ _)⟩
end MCWDClassification
