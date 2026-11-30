module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import FunctionTheory.Conformal.AnalyticCircleArc

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Extend the reused affine Cayley circle coordinate to retain the
actual disc side as well as the boundary. This is the single-circle
coordinate used in the compact surface-core atlas. -/
theorem exists_round_disc_halfplane_coordinate
    (c p : ℂ) (r : ℝ) (hr : 0 < r) (hp : p ∈ sphere c r) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      ∀ z ∈ e.source,
        (z ∈ ball c r ↔ 0 < (e z).re) ∧
        (z ∈ closedBall c r ↔ 0 ≤ (e z).re) ∧
        (z ∈ sphere c r ↔ (e z).re = 0) := by
  have hpn : ‖p - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hp
  have hpc : p - c ≠ 0 := norm_ne_zero_iff.mp (by rw [hpn]; exact hr.ne')
  let A := fun z => (z - c) / (p - c)
  let T := fun z => FunctionTheory.cayleyCoordinate (A z)
  let S : Set ℂ := {z | 1 + A z ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun
    (continuous_const.add ((continuous_id.sub continuous_const).div_const (p - c))) continuous_const
  have hd : DifferentiableOn ℂ T S := by
    intro z hz
    exact ((FunctionTheory.differentiableAt_cayleyCoordinate hz).comp z
      ((differentiableAt_id.sub_const c).div_const (p - c))).differentiableWithinAt
  have hi : InjOn T S := by
    intro z hz w hw he
    have hA := FunctionTheory.cayleyCoordinate_injOn hz hw he
    exact sub_left_inj.mp ((div_left_inj' hpc).mp hA)
  let e := hd.toOpenPartialHomeomorph hS hi
  have hpS : p ∈ S := by simp [S, A, div_self hpc]
  have hes : e.source = S := hd.toOpenPartialHomeomorph_source hS hi
  have hef : (e : ℂ → ℂ) = T := hd.toOpenPartialHomeomorph_coe hS hi
  have het : e.target = T '' S := hd.toOpenPartialHomeomorph_target hS hi
  have hden (z : ℂ) (hz : z ∈ e.source) : 0 < normSq (1 + A z) := by
    have hzn : 1 + A z ≠ 0 := by
      change z ∈ S
      rwa [hes] at hz
    rw [normSq_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hzn)
  have hpos (z : ℂ) (hz : z ∈ e.source) :
      0 < (e z).re ↔ ‖A z‖ < 1 := by
    rw [hef]
    change 0 < (FunctionTheory.cayleyCoordinate (A z)).re ↔ ‖A z‖ < 1
    rw [FunctionTheory.re_cayleyCoordinate, div_pos_iff_of_pos_right (hden z hz), normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg (A z)]
  have hnonneg (z : ℂ) (hz : z ∈ e.source) :
      0 ≤ (e z).re ↔ ‖A z‖ ≤ 1 := by
    rw [hef]
    change 0 ≤ (FunctionTheory.cayleyCoordinate (A z)).re ↔ ‖A z‖ ≤ 1
    rw [FunctionTheory.re_cayleyCoordinate, div_nonneg_iff, normSq_eq_norm_sq]
    constructor
    · rintro (⟨hn, _⟩ | ⟨_, hb⟩)
      · nlinarith [norm_nonneg (A z)]
      · exact (not_le_of_gt (hden z hz) hb).elim
    · intro hn
      exact Or.inl ⟨by nlinarith [norm_nonneg (A z)], (hden z hz).le⟩
  have hzero (z : ℂ) (hz : z ∈ e.source) :
      (e z).re = 0 ↔ ‖A z‖ = 1 := by
    rw [hef]
    change (FunctionTheory.cayleyCoordinate (A z)).re = 0 ↔ ‖A z‖ = 1
    rw [FunctionTheory.re_cayleyCoordinate, div_eq_zero_iff,
      or_iff_left (hden z hz).ne', normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg (A z)]
  refine ⟨e, hes.symm ▸ hpS, ?_, ?_, ?_, ?_⟩
  · rw [hef]
    change FunctionTheory.cayleyCoordinate ((p - c) / (p - c)) = 0
    simp [div_self hpc]
  · simpa only [hef, hes] using hd.analyticOnNhd hS
  · rw [het]
    exact (hd.differentiableOn_toOpenPartialHomeomorph_symm hS hi).analyticOnNhd
      (by simpa only [het] using e.open_target)
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hpos z hz]
      simp only [mem_ball, dist_eq_norm, A, norm_div, hpn, div_lt_one hr]
    · rw [hnonneg z hz]
      simp only [mem_closedBall, dist_eq_norm, A, norm_div, hpn, div_le_one hr]
    · rw [hzero z hz]
      simp only [mem_sphere, dist_eq_norm, A, norm_div, hpn, div_eq_one_iff_eq hr.ne']

#print axioms exists_round_disc_halfplane_coordinate
end MCWDClassification
