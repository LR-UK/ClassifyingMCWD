module
public import MCWDClassification.TransverseCornerRounding

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function
noncomputable section
namespace MCWDClassification

/-- The existing explicit corner homeomorphism also straightens the
union of the two positive coordinate half-planes, after a rotation.
This is the three-quadrant side occurring at a disc-union corner. -/
theorem exists_right_halfplane_coordinate_of_positive_union
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (S : Set X) (p : X) (hp : p ∈ e.source) (he0 : e p = 0)
    (hS : ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re ∨ 0 < (e x).im) :
    ∃ q : OpenPartialHomeomorph X ℂ,
      p ∈ q.source ∧ q.source = e.source ∧ q p = 0 ∧
      ∀ x ∈ q.source, x ∈ S ↔ 0 < (q x).re := by
  let H := negativeQuadrantCornerHomeomorph.trans
    (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
  have hH (z : ℂ) : (H z).re = max z.re z.im := by
    change (-Complex.I * negativeQuadrantCornerHomeomorph z).re = max z.re z.im
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
      Complex.I_im, neg_mul, one_mul, zero_sub, neg_neg]
    rfl
  let q := e.trans H.toOpenPartialHomeomorph
  refine ⟨q, ⟨hp, mem_univ _⟩, by ext x; simp [q], ?_, ?_⟩
  · change H (e p) = 0
    rw [he0]
    change -Complex.I * negativeQuadrantCornerHomeomorph 0 = 0
    rw [negativeQuadrantCornerHomeomorph_zero, mul_zero]
  · intro x hx
    change x ∈ S ↔ 0 < (H (e x)).re
    rw [hH]
    exact (hS x hx.1).trans lt_max_iff.symm

#print axioms exists_right_halfplane_coordinate_of_positive_union
end MCWDClassification
