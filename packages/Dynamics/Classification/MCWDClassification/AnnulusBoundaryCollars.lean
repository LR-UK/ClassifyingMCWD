module
public import MCWDClassification.AnnulusCoordinateBoundaryLimit
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- A round annulus is the exponential image of a vertical strip. -/
theorem exp_image_vertical_strip (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.exp '' {z : ℂ | Real.log a < z.re ∧ z.re < Real.log b} =
      {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change a < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < b
    rw [Complex.norm_exp]
    constructor
    · simpa only [Real.exp_log ha] using Real.exp_lt_exp.mpr hz.1
    · simpa only [Real.exp_log hb] using Real.exp_lt_exp.mpr hz.2
  · intro hw
    have hw0 : 0 < ‖w‖ := ha.trans hw.1
    refine ⟨Complex.log w, ?_, Complex.exp_log (norm_pos_iff.mp hw0)⟩
    change Real.log a < (Complex.log w).re ∧ (Complex.log w).re < Real.log b
    rw [Complex.log_re]
    exact ⟨Real.log_lt_log ha hw.1, Real.log_lt_log hw0 hw.2⟩

/-- In particular, every positive-radius open annular collar is connected. -/
theorem isPreconnected_round_annulus (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} := by
  rw [← exp_image_vertical_strip a b ha hb]
  exact ((convex_halfSpace_re_gt (Real.log a)).inter
    (convex_halfSpace_re_lt (Real.log b))).isPreconnected.image _
    Complex.continuous_exp.continuousOn

/-- Each sufficiently thin boundary collar is mapped entirely to one
side of any fixed middle band in the target annulus. -/
theorem annulus_coordinate_boundary_collar_sides
    (e : OpenPartialHomeomorph ℂ ℂ) (r s a b : ℝ)
    (hr : 0 < r) (hr1 : r < 1)
    (hs : e.source = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | s < ‖z‖ ∧ ‖z‖ < 1})
    (hsa : s < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∃ c d : ℝ, r < c ∧ c < 1 ∧ r < d ∧ d < 1 ∧
      ((∀ z : ℂ, r < ‖z‖ ∧ ‖z‖ < c → ‖e z‖ < a) ∨
       (∀ z : ℂ, r < ‖z‖ ∧ ‖z‖ < c → b < ‖e z‖)) ∧
      ((∀ z : ℂ, d < ‖z‖ ∧ ‖z‖ < 1 → ‖e z‖ < a) ∨
       (∀ z : ℂ, d < ‖z‖ ∧ ‖z‖ < 1 → b < ‖e z‖)) := by
  have hKt : {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} ⊆ e.target := by
    intro w hw
    rw [ht]
    exact ⟨hsa.trans_le hw.1, hw.2.trans_lt hb1⟩
  obtain ⟨u, v, hu, hv, hesc⟩ := annulus_coordinate_uniform_compact_escape
    e r hr1 hs _ (isCompact_closed_radial_band a b) hKt
  let c := min u ((r + 1) / 2)
  let d := max v ((r + 1) / 2)
  have hrc : r < c := lt_min hu (by linarith)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hrd : r < d := lt_of_lt_of_le (by linarith : r < (r + 1) / 2) (le_max_right _ _)
  have hd1 : d < 1 := max_lt hv (by linarith)
  have hcin : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < c} ⊆ e.source := by
    intro z hz
    rw [hs]
    exact ⟨hz.1, hz.2.trans hc1⟩
  have hdin : {z : ℂ | d < ‖z‖ ∧ ‖z‖ < 1} ⊆ e.source := by
    intro z hz
    rw [hs]
    exact ⟨hrd.trans hz.1, hz.2⟩
  have hout (z : ℂ) (hz : z ∈ e.source) (hside : ‖z‖ < u ∨ v < ‖z‖) :
      ‖e z‖ < a ∨ b < ‖e z‖ := by
    have h := hesc z hz hside
    change ¬ (a ≤ ‖e z‖ ∧ ‖e z‖ ≤ b) at h
    rcases lt_or_ge (‖e z‖) a with hlt | hle
    · exact Or.inl hlt
    · exact Or.inr (lt_of_not_ge (fun hle' => h ⟨hle, hle'⟩))
  refine ⟨c, d, hrc, hc1, hrd, hd1, ?_, ?_⟩
  · exact connected_coordinate_image_one_side e _
      (isPreconnected_round_annulus r c hr (hr.trans hrc)) hcin a b hab
      (fun z hz => hout z (hcin hz) (Or.inl (hz.2.trans_le (min_le_left _ _))))
  · exact connected_coordinate_image_one_side e _
      (isPreconnected_round_annulus d 1 (hr.trans hrd) zero_lt_one) hdin a b hab
      (fun z hz => hout z (hdin hz) (Or.inr ((le_max_left _ _).trans_lt hz.1)))

end MCWDClassification
