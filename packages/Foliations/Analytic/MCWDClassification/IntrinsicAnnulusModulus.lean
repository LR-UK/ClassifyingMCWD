module
public import MCWDClassification.RoundAnnulusRigidity
public import MCWDClassification.StripQuotientModulus
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section
open Set Filter Topology
open scoped ENNReal
noncomputable section
namespace MCWDClassification

/-- Extended modulus of the normalised round annulus; radius zero denotes
the punctured disc and has infinite modulus. -/
def extendedRoundAnnulusModulus (r : ℝ) : ℝ≥0∞ :=
  if r = 0 then ⊤ else ENNReal.ofReal (roundAnnulusModulus r 1)

/-- Intrinsic modulus of a surface admitting a conformal round-annulus model.
The value is zero on surfaces without such a model. The using theorems
supply a model, and radius uniqueness removes dependence on the choice. -/
def conformalAnnulusModulus (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] : ℝ≥0∞ := by
  classical
  exact if h : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ HasConformalRoundAnnulusModel M r
    then extendedRoundAnnulusModulus h.choose else 0

/-- Every conformal annulus model computes the same intrinsic modulus. -/
theorem conformalAnnulusModulus_eq_of_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hmodel : HasConformalRoundAnnulusModel M r) :
    conformalAnnulusModulus M = extendedRoundAnnulusModulus r := by
  classical
  have h : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ HasConformalRoundAnnulusModel M t :=
    ⟨r, hr0, hr1, hmodel⟩
  unfold conformalAnnulusModulus
  rw [dite_eq_left h]
  have heq := conformal_round_annulus_model_radius_unique h.choose r
    h.choose_spec.1 h.choose_spec.2.1 hr0 hr1 h.choose_spec.2.2 hmodel
  rw [heq]

/-- A punctured-disc model has infinite intrinsic modulus. -/
theorem conformalAnnulusModulus_eq_top_of_puncturedDisc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (hmodel : HasConformalRoundAnnulusModel M 0) : conformalAnnulusModulus M = ⊤ := by
  rw [conformalAnnulusModulus_eq_of_model 0 le_rfl zero_lt_one hmodel]
  simp [extendedRoundAnnulusModulus]

/-- Positive-radius models have the usual finite round-annulus modulus. -/
theorem conformalAnnulusModulus_eq_of_positive_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hmodel : HasConformalRoundAnnulusModel M r) :
    conformalAnnulusModulus M = ENNReal.ofReal (roundAnnulusModulus r 1) := by
  rw [conformalAnnulusModulus_eq_of_model r hr0.le hr1 hmodel]
  simp only [extendedRoundAnnulusModulus, ne_of_gt hr0, ite_false]

end MCWDClassification
