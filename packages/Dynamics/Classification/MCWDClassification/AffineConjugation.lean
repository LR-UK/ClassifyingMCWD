module
public import MCWDClassification.BoundaryCayleyAffine
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- In affine coordinates, conjugation scales the translation parameter. -/
theorem affine_conjugate_translation (φ : ℂ → ℂ) (e d : DiscAut) (s b t : ℝ)
    (he : ∀ z : unitDisc, φ (e.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hd : ∀ z : unitDisc, φ (d.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) :
    ∀ z : unitDisc, φ ((e * d * e⁻¹).val z : ℂ) = φ (z : ℂ) + ((s * t : ℝ) : ℂ) := by
  intro z
  have h := he (e.val.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  change φ (e.val (d.val (e.val.symm z)) : ℂ) = _
  rw [he, hd]
  push_cast
  linear_combination -h

/-- An affine commutator is a translation, with its parameter explicit. -/
theorem affine_commutator_translation (φ : ℂ → ℂ) (e f : DiscAut) (s b u v : ℝ)
    (he : ∀ z : unitDisc, φ (e.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hf : ∀ z : unitDisc, φ (f.val z : ℂ) = (u : ℂ) * φ (z : ℂ) + (v : ℂ)) :
    ∀ z : unitDisc, φ ((e * f * e⁻¹ * f⁻¹).val z : ℂ) =
      φ (z : ℂ) + ((s * v + b - u * b - v : ℝ) : ℂ) := by
  intro z
  have hE := he (e.val.symm (f.val.symm z))
  have hF := hf (f.val.symm z)
  rw [Homeomorph.apply_symm_apply] at hE hF
  change φ (e.val (f.val (e.val.symm (f.val.symm z))) : ℂ) = _
  rw [he, hf]
  push_cast
  linear_combination -hF - (u : ℂ) * hE

/-- Iterating the conjugation produces the geometric progression of
translation parameters used to contradict discreteness. -/
theorem affine_power_conjugate_translation (φ : ℂ → ℂ) (e d : DiscAut) (s b t : ℝ)
    (he : ∀ z : unitDisc, φ (e.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hd : ∀ z : unitDisc, φ (d.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) (n : ℕ) :
    ∀ z : unitDisc, φ (((e ^ n) * d * (e ^ n)⁻¹).val z : ℂ) =
      φ (z : ℂ) + ((s ^ n * t : ℝ) : ℂ) := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    have hgroup : e ^ (n + 1) * d * (e ^ (n + 1))⁻¹ =
        e * (e ^ n * d * (e ^ n)⁻¹) * e⁻¹ := by
      rw [pow_succ']
      group
    rw [hgroup]
    simpa only [pow_succ', mul_assoc] using
      affine_conjugate_translation φ e (e ^ n * d * (e ^ n)⁻¹) s b (s ^ n * t) he ih

end MCWDClassification
