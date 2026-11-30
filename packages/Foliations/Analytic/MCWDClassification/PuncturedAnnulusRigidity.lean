module
public import MCWDClassification.PuncturedAnnulusExtension
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- A holomorphic extension whose punctured-disc values have norm below
one also has norm below one at the puncture, by the maximum principle. -/
theorem norm_extension_zero_lt_one (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖f z‖ < 1) : ‖f 0‖ < 1 := by
  by_contra hn
  have hzero : 1 ≤ ‖f 0‖ := le_of_not_gt hn
  have hm : IsMaxOn (norm ∘ f) (ball (0 : ℂ) 1) 0 := by
    intro z hz
    by_cases h : z = 0
    · subst z; exact le_refl _
    · exact (hb z hz h).le.trans hzero
  have hc := Complex.eq_const_of_exists_max hf (mem_ball_self zero_lt_one) hm
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball, dist_eq_norm, norm_div]
  have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hlt := hb (1 / 2) hz hne
  rw [hc hz] at hlt
  exact (not_lt_of_ge hzero) hlt

/-- A holomorphic annulus coordinate on a punctured disc cannot have a
positive inner radius in its target. This distinguishes the infinite-modulus
case without assuming a classification of annulus biholomorphisms. -/
theorem punctured_annulus_coordinate_inner_radius_zero
    (e : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : e.source = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1})
    (ht : e.target = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1})
    (he : DifferentiableOn ℂ e e.source) : r = 0 := by
  by_contra hne
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hne)
  obtain ⟨f, hf, hfe, hfront⟩ := punctured_annulus_coordinate_extension e r hs ht he
  have hbounds : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → r < ‖f z‖ ∧ ‖f z‖ < 1 := by
    intro z hz hnz
    have hzs : z ∈ e.source := by
      rw [hs]
      exact ⟨norm_pos_iff.mpr hnz, mem_ball_zero_iff.mp hz⟩
    rw [hfe hzs]
    have h := e.map_source hzs
    rwa [ht] at h
  have hf0 := norm_extension_zero_lt_one f hf (fun z hz hnz => (hbounds z hz hnz).2)
  rw [ht] at hfront
  have hnorm : ‖f 0‖ = r :=
    (norm_eq_boundary_radius_of_mem_frontier r (f 0) hfront).resolve_right (ne_of_lt hf0)
  have hfnz : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
    intro z hz
    apply norm_pos_iff.mp
    by_cases h : z = 0
    · simpa only [h, hnorm] using hrpos
    · exact hrpos.trans (hbounds z hz h).1
  let g : ℂ → ℂ := fun z => (r : ℂ) / f z
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := (differentiableOn_const (r : ℂ)).div hf hfnz
  have hg0 := norm_extension_zero_lt_one g hg (by
    intro z hz hnz
    change ‖(r : ℂ) / f z‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    exact (div_lt_one (norm_pos_iff.mpr (hfnz z hz))).mpr (hbounds z hz hnz).1)
  have hgzero : ‖g 0‖ = 1 := by
    simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos, hnorm,
      div_self (ne_of_gt hrpos)]
  rw [hgzero] at hg0
  exact (lt_irrefl (1 : ℝ)) hg0

/-- The punctured-disc alternative is independent of the chosen conformal
round-annulus coordinate on the surface. -/
theorem conformal_round_model_radius_zero_of_puncturedDisc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (hzero : HasConformalRoundAnnulusModel M 0)
    (r : ℝ) (hr : 0 ≤ r) (hmodel : HasConformalRoundAnnulusModel M r) : r = 0 := by
  obtain ⟨e, hs, ht, he, hei⟩ := compare_conformal_round_annulus_models 0 r hzero hmodel
  exact punctured_annulus_coordinate_inner_radius_zero e r hr hs ht he

end MCWDClassification
