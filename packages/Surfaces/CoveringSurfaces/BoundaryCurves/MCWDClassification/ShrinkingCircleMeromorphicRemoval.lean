module
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex Bornology
open scoped Topology
namespace MCWDClassification

/-- The annular maximum-principle step in Taylor Proposition28.2:
a single bound on genuinely shrinking complete circles bounds the SAME
holomorphic function on a punctured neighbourhood, without a monotonicity
premise on the chosen radii. -/
theorem punctured_norm_bound_of_shrinking_circle_bounds
    (f : ℂ → ℂ) {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R \ {0}))
    (ρ : ℕ → ℝ) (hρ : ∀ n,0 < ρ n ∧ ρ n < R)
    (hlim : Tendsto ρ atTop (𝓝 0)) (M : ℝ)
    (hbound : ∀ n z,‖z‖ = ρ n → ‖f z‖ ≤ M) :
    ∀ z ∈ ball (0 : ℂ) (ρ 0) \ {0},‖f z‖ ≤ M := by
  intro z hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hzpos)).exists
  let U : Set ℂ := ball 0 (ρ 0) \ closedBall 0 (ρ j)
  have hclOuter : closure U ⊆ closedBall (0 : ℂ) (ρ 0) :=
    closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall
  have hclInner : closure U ⊆ (ball (0 : ℂ) (ρ j))ᶜ := by
    apply closure_minimal _ isOpen_ball.isClosed_compl
    intro w hw hwb
    exact hw.2 (ball_subset_closedBall hwb)
  have hclU : closure U ⊆ ball (0 : ℂ) R \ {0} := by
    intro w hw
    have hwout : ‖w‖ ≤ ρ 0 := mem_closedBall_zero_iff.mp (hclOuter hw)
    have hwin : ρ j ≤ ‖w‖ := by
      apply le_of_not_gt
      intro hh
      exact hclInner hw (mem_ball_zero_iff.mpr hh)
    refine ⟨mem_ball_zero_iff.mpr (hwout.trans_lt (hρ 0).2),?_⟩
    intro hw0
    have hw0' : w = 0 := hw0
    rw [hw0',norm_zero] at hwin
    linarith [(hρ j).1]
  have hzU : z ∈ U := by
    refine ⟨hz.1,?_⟩
    intro hh
    have hh' := mem_closedBall_zero_iff.mp hh
    linarith
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset sdiff_subset) ((hf.mono hclU).diffContOnCl) ?_ (subset_closure hzU)
  intro w hw
  have hh : w ∈ frontier (ball (0 : ℂ) (ρ 0)) ∪ frontier (closedBall (0 : ℂ) (ρ j)) := by
    have hs := frontier_inter_subset (ball (0 : ℂ) (ρ 0)) (closedBall (0 : ℂ) (ρ j))ᶜ hw
    rcases hs with hs | hs
    · exact Or.inl hs.1
    · exact Or.inr (by simpa only [frontier_compl] using hs.2)
  rcases hh with hh | hh
  · exact hbound 0 w (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hh))
  · exact hbound j w (mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hh))

/-- The preceding ACTUAL circle bound gives meromorphic extension through
zero by Mathlib's removable-singularity theorem. The assigned value at the
puncture is immaterial in the existing meromorphic germ convention. -/
theorem meromorphicAt_zero_of_shrinking_circle_bounds
    (f : ℂ → ℂ) {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R \ {0}))
    (ρ : ℕ → ℝ) (hρ : ∀ n,0 < ρ n ∧ ρ n < R)
    (hlim : Tendsto ρ atTop (𝓝 0)) (M : ℝ)
    (hbound : ∀ n z,‖z‖ = ρ n → ‖f z‖ ≤ M) : MeromorphicAt f 0 := by
  classical
  have hs : ball (0 : ℂ) (ρ 0) \ {0} ⊆ ball 0 R \ {0} :=
    fun z hz => ⟨(ball_subset_ball (hρ 0).2.le) hz.1,hz.2⟩
  have hb : BddAbove ((norm ∘ f) '' (ball (0 : ℂ) (ρ 0) \ {0})) := by
    refine ⟨M,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact punctured_norm_bound_of_shrinking_circle_bounds f hf ρ hρ hlim M hbound z hz
  let F := update f 0 (limUnder (𝓝[≠] (0 : ℂ)) f)
  have hd : DifferentiableOn ℂ F (ball (0 : ℂ) (ρ 0)) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (ball_mem_nhds 0 (hρ 0).1) (hf.mono hs) hb
  have ha : AnalyticAt ℂ F 0 := hd.analyticAt (ball_mem_nhds 0 (hρ 0).1)
  exact ha.meromorphicAt.congr (Function.update_eventuallyEq_nhdsNE f 0 0 _)

end MCWDClassification
