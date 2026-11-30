module
public import MCWDClassification.External.BlaschkePairCollapse
public import FunctionTheory.Conformal.BlaschkeProper
public import MCWDClassification.NearIdentityCompactInjectivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Set Metric Filter FunctionTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The degree-two family in the proof of Proposition 7.1 (received
update5 lines 1698–1706), using the existing two-zero Blaschke constructor. -/
def modelBlaschke (a : ℝ) (ha : |a| < 1) : FiniteBlaschkeProduct :=
  FiniteBlaschkeProduct.collapsePair ⟨0, by simp⟩
    ⟨-(a : ℂ), by simpa [Complex.norm_real] using ha⟩

@[simp] theorem modelBlaschke_degreePred (a : ℝ) (ha : |a| < 1) :
    (modelBlaschke a ha).degreePred = 1 := rfl

/-- The rational expression used in the manuscript. -/
def modelBlaschkeEval (a : ℝ) (z : ℂ) : ℂ :=
  z * (z + (a : ℂ)) / (1 + (a : ℂ) * z)

theorem modelBlaschke_eval (a : ℝ) (ha : |a| < 1) (z : ℂ) :
    (modelBlaschke a ha).eval z = modelBlaschkeEval a z := by
  change (1 : ℂ) * (∏ i : Fin 2,
    blaschkeFactor (if i = 0 then 0 else -(a : ℂ)) z) = _
  rw [Fin.prod_univ_two]
  simp [blaschkeFactor, modelBlaschkeEval, mul_div_assoc]

@[simp] theorem modelBlaschkeEval_zero (a : ℝ) : modelBlaschkeEval a 0 = 0 := by
  simp [modelBlaschkeEval]

theorem modelBlaschkeEval_den_ne_zero {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 + (a : ℂ) * z ≠ 0 := by
  simpa using blaschke_denominator_ne_zero
    (a := -(a : ℂ)) (by simpa [Complex.norm_real] using ha) hz

theorem modelBlaschkeEval_analyticOnNhd {a : ℝ} (ha : |a| < 1) :
    AnalyticOnNhd ℂ (modelBlaschkeEval a) (closedBall 0 1) := by
  have heq : (modelBlaschke a ha).eval = modelBlaschkeEval a :=
    funext (modelBlaschke_eval a ha)
  exact heq ▸ (modelBlaschke a ha).analyticOnNhd_closedBall

theorem modelBlaschkeEval_mapsTo_disc {a : ℝ} (ha : |a| < 1) :
    MapsTo (modelBlaschkeEval a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff, ← modelBlaschke_eval a ha]
  exact (modelBlaschke a ha).norm_eval_lt_one (mem_ball_zero_iff.mp hz)

/-- Reuse of properness of finite Blaschke products, on actual disc subtypes. -/
theorem modelBlaschke_isProperMap (a : ℝ) (ha : |a| < 1) :
    IsProperMap (modelBlaschke a ha).discMap :=
  (modelBlaschke a ha).isProperMap_discMap

/-- The elementary derivative calculation, before the critical point is removed. -/
theorem modelBlaschkeEval_hasDerivAt {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (modelBlaschkeEval a)
      (((a : ℂ) * z ^ 2 + 2 * z + a) / (1 + (a : ℂ) * z) ^ 2) z := by
  have hd := modelBlaschkeEval_den_ne_zero ha hz
  convert ((hasDerivAt_id z).mul ((hasDerivAt_id z).add_const (a : ℂ))).div
    ((hasDerivAt_id z).const_mul (a : ℂ) |>.const_add 1) hd using 1 <;>
    dsimp [modelBlaschkeEval]
  congr 1
  ring

/-- Algebraic separation of the two possible points in a fibre. -/
theorem modelBlaschkeEval_eq_iff {a : ℝ} (ha : |a| < 1)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    modelBlaschkeEval a z = modelBlaschkeEval a w ↔
      z = w ∨ (a : ℂ) * z * w + z + w + a = 0 := by
  rw [modelBlaschkeEval, modelBlaschkeEval,
    div_eq_div_iff (modelBlaschkeEval_den_ne_zero ha hz)
      (modelBlaschkeEval_den_ne_zero ha hw)]
  have heq : z * (z + (a : ℂ)) * (1 + (a : ℂ) * w) -
      w * (w + (a : ℂ)) * (1 + (a : ℂ) * z) =
      (z - w) * ((a : ℂ) * z * w + z + w + a) := by ring
  rw [← sub_eq_zero, heq, mul_eq_zero, sub_eq_zero]

end MCWDClassification
