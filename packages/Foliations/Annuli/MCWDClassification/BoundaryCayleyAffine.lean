module
public import MCWDClassification.DiscCayleyAffine
public import MCWDClassification.BoundaryCayleyCoordinates
public import MCWDClassification.DiscRotations

@[expose] public section
open Set Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The existing disc rotation, packaged in the automorphism group. -/
def circleDiscAut (a : Circle) : DiscAut :=
  ⟨discRotationHomeomorph a a.norm_coe,
    discRotation_holomorphic a a.norm_coe,
    discRotation_holomorphic (a : ℂ)⁻¹ (by simp)⟩

@[simp] theorem circleDiscAut_apply (a : Circle) (z : unitDisc) :
    ((circleDiscAut a).val z : ℂ) = (a : ℂ) * (z : ℂ) := rfl

@[simp] theorem circleDiscAut_inv_apply (a : Circle) (z : unitDisc) :
    ((circleDiscAut a)⁻¹ |>.val z : ℂ) = (a : ℂ)⁻¹ * (z : ℂ) := rfl

/-- The closed-disc extension of a rotation is the same scalar multiplication. -/
theorem circleDiscAut_closed (a : Circle) (z : ClosedDisc) :
    discAutClosedMap (circleDiscAut a) z = (a : ℂ) * (z : ℂ) := by
  have h : (discAutClosedMap (circleDiscAut a) : ClosedDisc → ℂ) =
      (fun z : ClosedDisc => (a : ℂ) * (z : ℂ)) := by
    apply denseRange_discIntoClosedDisc.equalizer
      (discAutClosedMap (circleDiscAut a)).continuous
      (continuous_const.mul continuous_subtype_val)
    funext w
    exact discAutClosedMap_agrees (circleDiscAut a) w
  exact congrFun h z

/-- Conjugating by a rotation reduces any prescribed boundary fixed point
 to 1, so its Cayley coordinate has positive real affine action. -/
theorem discAut_boundaryCayley_real_affine (e : DiscAut) (a : Circle)
    (hfix : discAutClosedMap e ⟨a, by simp⟩ = (a : ℂ)) :
    ∃ s t : ℝ, 0 < s ∧ ∀ z : unitDisc,
      boundaryCayley a (e.val z : ℂ) =
        (s : ℂ) * boundaryCayley a (z : ℂ) + (t : ℂ) := by
  let r := circleDiscAut a
  let f := r⁻¹ * e * r
  have ha : (a : ℂ) ≠ 0 := norm_pos_iff.mp (by simp)
  have hri : r⁻¹ = circleDiscAut a⁻¹ := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    apply Subtype.ext
    rfl
  have hf : discAutClosedMap f ⟨1, by simp⟩ = 1 := by
    have hr1 : discAutClosedSelfMap r ⟨1, by simp⟩ = ⟨a, by simp⟩ := by
      apply Subtype.ext
      change discAutClosedMap (circleDiscAut a) _ = _
      rw [circleDiscAut_closed]
      simp
    have he : discAutClosedSelfMap e ⟨a, by simp⟩ = ⟨a, by simp⟩ := Subtype.ext hfix
    have hx := discAutClosedSelfMap_mul (r⁻¹ * e) r (⟨1, by simp⟩ : ClosedDisc)
    rw [hr1, discAutClosedSelfMap_mul r⁻¹ e, he] at hx
    have hc := congrArg (fun v : ClosedDisc => (v : ℂ)) hx
    change discAutClosedMap f _ = discAutClosedMap r⁻¹ _ at hc
    rw [hc, hri, circleDiscAut_closed]
    simp [ha]
  obtain ⟨s, t, hs, hf⟩ := discAut_fix_one_cayley_real_affine f hf
  refine ⟨s, t, hs, ?_⟩
  intro z
  have h := hf (r⁻¹.val z)
  have heq : f.val (r⁻¹.val z) = r⁻¹.val (e.val z) := by
    change r⁻¹.val (e.val (r.val (r⁻¹.val z))) = _
    have hz : r.val (r⁻¹.val z) = z := r.val.apply_symm_apply z
    rw [hz]
  rw [heq] at h
  exact h

end MCWDClassification

