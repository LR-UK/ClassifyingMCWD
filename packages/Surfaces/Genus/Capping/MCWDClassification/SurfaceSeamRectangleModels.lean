module
public import MCWDClassification.SurfaceCapNormalScale
public import MCWDClassification.SurfaceCoreHalfRectangleCoordinates

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- The common planar rectangle for the two matching half-patches. -/
def surfaceSeamRectangle (I : Set ℝ) (a : ℝ) : Set ℂ :=
  {z | -a < z.re ∧ z.re < a ∧ z.im ∈ I}

/-- The common rectangle is open when its angular interval is open. -/
theorem isOpen_surfaceSeamRectangle (I : Set ℝ) (hI : IsOpen I) (a : ℝ) :
    IsOpen (surfaceSeamRectangle I a) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (hI.preimage Complex.continuous_im))

/-- Regard the actual lower half-strip as a relatively closed half of
the common open rectangle, by the identity on complex coordinates. -/
def lowerHalfStripRectangleHomeomorph (I : Set ℝ) (a : ℝ) (ha : 0 < a) :
    {z : ℂ | -a < z.re ∧ z.re ≤ 0 ∧ z.im ∈ I} ≃ₜ
      {z : surfaceSeamRectangle I a | z.val.re ≤ 0} where
  toFun z := ⟨⟨z.val,z.property.1,lt_of_le_of_lt z.property.2.1 ha,z.property.2.2⟩,
    z.property.2.1⟩
  invFun z := ⟨z.val.val,z.val.property.1,z.property,z.val.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The actual core half-rectangle is the other relatively closed half
of the same open rectangle, also by the identity coordinate. -/
def upperHalfRectangleHomeomorph (I : Set ℝ) (a : ℝ) (ha : 0 < a) :
    {z : ℂ | 0 ≤ z.re ∧ z.re < a ∧ z.im ∈ I} ≃ₜ
      {z : surfaceSeamRectangle I a | 0 ≤ z.val.re} where
  toFun z := ⟨⟨z.val,lt_of_lt_of_le (neg_neg_of_pos ha) z.property.1,
    z.property.2.1,z.property.2.2⟩,z.property.1⟩
  invFun z := ⟨z.val.val,z.property,z.val.property.2.1,z.val.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The two relatively closed halves cover the actual rectangle. -/
theorem surfaceSeamRectangle_halves_cover (I : Set ℝ) (a : ℝ) :
    {z : surfaceSeamRectangle I a | z.val.re ≤ 0} ∪
      {z : surfaceSeamRectangle I a | 0 ≤ z.val.re} = univ := by
  ext z
  exact iff_true_intro (le_total z.val.re 0)

end MCWDClassification
#print axioms MCWDClassification.surfaceSeamRectangle
#print axioms MCWDClassification.isOpen_surfaceSeamRectangle
#print axioms MCWDClassification.lowerHalfStripRectangleHomeomorph
#print axioms MCWDClassification.upperHalfRectangleHomeomorph
#print axioms MCWDClassification.surfaceSeamRectangle_halves_cover
