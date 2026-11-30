module
public import MCWDClassification.DiscAutomorphismActionCompactness

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Quadratic numerator of a hyperbolic-cosine energy level set. -/
def discCentreQuadratic (A B C D : ℝ) (z : ℂ) : ℝ :=
  A + B * ‖z‖ ^ 2 + C * z.re + D * z.im

/-- Strict midpoint identity for the quadratic numerator. -/
theorem discCentreQuadratic_midpoint (A B C D : ℝ) (a b : ℂ) :
    discCentreQuadratic A B C D ((a + b) / 2) =
      (discCentreQuadratic A B C D a + discCentreQuadratic A B C D b) / 2 -
        B * ‖a - b‖ ^ 2 / 4 := by
  simp only [discCentreQuadratic, Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.div_re, Complex.div_im]
  ring
/-- A nonnegative quadratic with positive radial coefficient has at most one
zero in the open disc. This will identify a unique finite-orbit centre. -/
theorem discCentreQuadratic_unique_zero (A B C D : ℝ) (hB : 0 < B)
    (hQ : ∀ z : unitDisc, 0 ≤ discCentreQuadratic A B C D (z : ℂ))
    (a b : unitDisc) (ha : discCentreQuadratic A B C D (a : ℂ) = 0)
    (hb : discCentreQuadratic A B C D (b : ℂ) = 0) : a = b := by
  have ha' : ‖(a : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using a.property
  have hb' : ‖(b : ℂ)‖ < 1 := by simpa [unitDisc, Metric.mem_ball] using b.property
  have hm : ((a : ℂ) + (b : ℂ)) / 2 ∈ unitDisc := by
    simp only [unitDisc, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right]
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    have h := norm_add_le (a : ℂ) (b : ℂ)
    linarith
  have h := hQ ⟨_, hm⟩
  change 0 ≤ discCentreQuadratic A B C D (((a : ℂ) + (b : ℂ)) / 2) at h
  rw [discCentreQuadratic_midpoint, ha, hb] at h
  have hz : ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(a : ℂ) - (b : ℂ)‖]
  have hn : ‖(a : ℂ) - (b : ℂ)‖ = 0 := by nlinarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

end MCWDClassification
