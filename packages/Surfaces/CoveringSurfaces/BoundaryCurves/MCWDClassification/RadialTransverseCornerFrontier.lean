module
public import MCWDClassification.RadialTransverseTwoCoordinate
public import MCWDClassification.TransverseCornerRounding
public import MCWDClassification.LocalHalfPlaneFrontier

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

private def cornerReflectRe : ℂ ≃ₜ ℂ where
  toFun z := ⟨-z.re,z.im⟩
  invFun z := ⟨-z.re,z.im⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.neg.prodMk Complex.continuous_im)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.neg.prodMk Complex.continuous_im)

/-- The constructed transverse pair coordinates round either occupied
quadrant to a half-plane. The sign choice does not change the radial bound. -/
theorem exists_radial_cut_lower_halfplane_of_pair_coordinate
    {W : Set ℂ} (e q : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (R : ℝ)
    (hp : p ∈ q.source) (hsource : q.source ⊆ e.source) (hzero : q p = 0)
    (hR : 0 < R)
    (hcoord : ∀ w ∈ q.source, (q w).re = (e w).re ∧ (q w).im = ‖w‖^2-R^2)
    (hside : (∀ w ∈ e.source, w ∈ W ↔ (e w).re < 0) ∨
      (∀ w ∈ e.source, w ∈ W ↔ 0 < (e w).re)) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ,
      p ∈ c.source ∧ c.source ⊆ e.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ W ∩ ball (0 : ℂ) R ↔ (c w).im < 0 := by
  have hball (w : ℂ) : w ∈ ball (0 : ℂ) R ↔ ‖w‖^2-R^2 < 0 := by
    simp only [mem_ball,dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  rcases hside with hleft | hright
  · let c := q.trans negativeQuadrantCornerHomeomorph.toOpenPartialHomeomorph
    refine ⟨c,⟨hp,mem_univ _⟩,fun _ hw => hsource hw.1,?_,?_⟩
    · change negativeQuadrantCornerHomeomorph (q p) = 0
      rw [hzero,negativeQuadrantCornerHomeomorph_zero]
    · intro w hw
      change (w ∈ W ∧ w ∈ ball (0 : ℂ) R) ↔
        (negativeQuadrantCornerHomeomorph (q w)).im < 0
      rw [negativeQuadrantCornerHomeomorph_im_lt_zero,
        (hcoord w hw.1).1,(hcoord w hw.1).2,←hleft w (hsource hw.1),←hball]
  · let A := cornerReflectRe.trans negativeQuadrantCornerHomeomorph
    let c := q.trans A.toOpenPartialHomeomorph
    refine ⟨c,⟨hp,mem_univ _⟩,fun _ hw => hsource hw.1,?_,?_⟩
    · change negativeQuadrantCornerHomeomorph (cornerReflectRe (q p)) = 0
      rw [hzero]
      have href : cornerReflectRe (0 : ℂ) = 0 := by
        change (⟨-(0 : ℝ),(0 : ℝ)⟩ : ℂ) = 0
        apply Complex.ext <;> simp
      rw [href]
      exact negativeQuadrantCornerHomeomorph_zero
    · intro w hw
      change (w ∈ W ∧ w ∈ ball (0 : ℂ) R) ↔
        (negativeQuadrantCornerHomeomorph (cornerReflectRe (q w))).im < 0
      rw [negativeQuadrantCornerHomeomorph_im_lt_zero]
      change (w ∈ W ∧ w ∈ ball (0 : ℂ) R) ↔ -(q w).re < 0 ∧ (q w).im < 0
      rw [(hcoord w hw.1).1,(hcoord w hw.1).2,hright w (hsource hw.1),hball]
      constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,h2⟩

/-- Actual radial transversality plus an occupied-side certificate constructs
an axis chart for the OWN frontier of W∩ball. The coordinate and frontier
conclusions are outputs, not assumptions. The outstanding actual Jordan-side
application is represented precisely by hside. -/
theorem exists_radial_transverse_cut_frontier_axis_of_one_sided_coordinate
    {W : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (t R : ℝ)
    (hp : p ∈ e.source) (hei : AnalyticOnNhd ℂ e.symm e.target)
    (ht : (t : ℂ)*Complex.I ∈ e.target) (hpt : e.symm ((t : ℂ)*Complex.I) = p)
    (hR : 0 < R) (hpR : p ∈ sphere (0 : ℂ) R)
    (hψ : DifferentiableAt ℝ (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t)
    (hd : deriv (fun s : ℝ => dist (e.symm ((s : ℂ)*Complex.I)) (0 : ℂ)) t ≠ 0)
    (hside : (∀ w ∈ e.source, w ∈ W ↔ (e w).re < 0) ∨
      (∀ w ∈ e.source, w ∈ W ↔ 0 < (e w).re)) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ, p ∈ c.source ∧ c p = 0 ∧
      ∀ w ∈ c.source, w ∈ frontier (W ∩ ball (0 : ℂ) R) ↔ (c w).re = 0 := by
  obtain ⟨q,hpq,hqs,hq0,hq⟩ := exists_radial_transverse_two_coordinate e p t R hp hei ht hpt hR hpR hψ hd
  obtain ⟨c,hpc,_,hc0,hc⟩ := exists_radial_cut_lower_halfplane_of_pair_coordinate
    e q p R hpq hqs hq0 hR hq hside
  exact exists_frontier_axis_of_local_lower_halfplane c (W ∩ ball (0 : ℂ) R) p hpc hc0 hc

end MCWDClassification

