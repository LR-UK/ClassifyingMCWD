module
public import MCWDClassification.BlaschkeModelHoleStage
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The lower bound used for the increasing source parameters and radii. -/
def modelHoleLowerBound (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)

theorem modelHoleLowerBound_lt_one (n : ℕ) : modelHoleLowerBound n < 1 := by
  unfold modelHoleLowerBound
  have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem modelHoleLowerBound_tendsto : Tendsto modelHoleLowerBound atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1)
  simpa only [sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))

/-- A completed prefix with m maps and rows 0,...,m. Future values of the
stored functions are irrelevant; compatibility is required only in the
valid prefix. This records the source induction's actual invariants. -/
structure ModelHolePrefix (m : ℕ) where
  parameter : ℕ → ℝ
  radius : ℕ → ℝ
  holes : ℕ → FiniteDiscHoleFamily
  parameter_mem : ∀ k < m, parameter k ∈ Ioo 0 1
  radius_mem : ∀ k < m, radius k ∈ Ioo 0 1
  parameter_strict : ∀ i j, i < j → j < m → parameter i < parameter j
  radius_strict : ∀ i j, i < j → j < m → radius i < radius j
  parameter_lower : ∀ k < m, modelHoleLowerBound k < parameter k
  radius_lower : ∀ k < m, modelHoleLowerBound k < radius k
  radius_initial : 0 < m → radius 0 = 1 / 2
  initial_empty : m = 0 → (holes 0).support = ∅
  injective : ∀ k < m, InjOn (modelBlaschkeEval (parameter k)) (closedBall (0 : ℂ) (radius k))
  preimage : ∀ k < m, (holes k).support = ball (0 : ℂ) 1 ∩
    (modelBlaschkeEval (parameter k)) ⁻¹' (holes (k + 1)).support
  critical : ∀ k < m, (modelBlaschkeCritical (parameter k) : ℂ) ∈ (holes k).support
  zero : ∀ k ≤ m, (0 : ℂ) ∉ (holes k).support

namespace ModelHolePrefix

def empty : ModelHolePrefix 0 where
  parameter := fun _ => 0
  radius := fun _ => 0
  holes := fun _ => FiniteDiscHoleFamily.empty
  parameter_mem := by intro k hk; omega
  radius_mem := by intro k hk; omega
  parameter_strict := by intro i j hij hj; omega
  radius_strict := by intro i j hij hj; omega
  parameter_lower := by intro k hk; omega
  radius_lower := by intro k hk; omega
  radius_initial := by intro h; omega
  initial_empty := by intro h; exact FiniteDiscHoleFamily.support_empty
  injective := by intro k hk; omega
  preimage := by intro k hk; omega
  critical := by intro k hk; omega
  zero := by intro k hk; simp only [FiniteDiscHoleFamily.support_empty, notMem_empty, not_false_eq_true]

/-- Choose the next radius exactly as in the source; the empty prefix uses
r_0=1/2, and later radii enclose the old terminal compact support. -/
theorem exists_radius {m : ℕ} (S : ModelHolePrefix m) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ modelHoleLowerBound m < r ∧
      (∀ k < m, S.radius k < r) ∧
      (S.holes m).support ⊆ closedBall (0 : ℂ) r ∧ (m = 0 → r = 1 / 2) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨1 / 2, by norm_num, by norm_num, by norm_num [modelHoleLowerBound], ?_, ?_, ?_⟩
    · intro k hk
      omega
    · rw [S.initial_empty rfl]
      exact empty_subset _
    · intro h
      rfl
  · have hlast : m - 1 < m := by omega
    obtain ⟨r, hr0, hprev, hlo, hr1, hK⟩ := exists_model_radius_enclosing_compact
      (S.holes m).isCompact_support (S.holes m).support_subset_disc
      (S.radius_mem (m - 1) hlast).2 (modelHoleLowerBound_lt_one m)
    refine ⟨r, hr0, hr1, hlo, ?_, hK.trans ball_subset_closedBall, ?_⟩
    · intro k hk
      by_cases hkl : k = m - 1
      · simpa only [hkl] using hprev
      · exact (S.radius_strict k (m - 1) (by omega) hlast).trans hprev
    · intro h
      exact (hm h).elim

/-- Choose the next parameter beyond all previous ones and the lower
bound, with the critical-point and injectivity conditions for the chosen radius. -/
theorem exists_parameter {m : ℕ} (S : ModelHolePrefix m) {r : ℝ} (hr1 : r < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ modelHoleLowerBound m < α ∧
      (∀ k < m, S.parameter k < α) ∧ r < ‖(modelBlaschkeCritical α : ℂ)‖ ∧
      InjOn (modelBlaschkeEval α) (closedBall (0 : ℂ) r) := by
  let p : ℝ := if m = 0 then 0 else S.parameter (m - 1)
  have hp : p < 1 := by
    by_cases hm : m = 0
    · simp [p, hm]
    · simpa [p, hm] using (S.parameter_mem (m - 1) (by omega)).2
  obtain ⟨α, hα0, hαbound, hα1, hcrit, hi⟩ := exists_model_parameter hr1
    (max_lt hp (modelHoleLowerBound_lt_one m))
  have hpα : p < α := (le_max_left _ _).trans_lt hαbound
  refine ⟨α, hα0, hα1, (le_max_right _ _).trans_lt hαbound, ?_, hcrit, hi⟩
  intro k hk
  have hm : m ≠ 0 := by omega
  have hlast : m - 1 < m := by omega
  have hprev : S.parameter (m - 1) < α := by simpa [p, hm] using hpα
  by_cases hkl : k = m - 1
  · simpa only [hkl] using hprev
  · exact (S.parameter_strict k (m - 1) (by omega) hlast).trans hprev

end ModelHolePrefix
end MCWDClassification
