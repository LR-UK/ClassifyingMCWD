module
public import MCWDClassification.GeometricLimitConjugacy
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Conjugating disc groups transports their orbit relation exactly. -/
theorem disc_orbit_relation_conjugacy
    (A B : ClosedSubgroup DiscAut) (E : DiscAut)
    (hc : A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup)
    (a b : unitDisc) :
    (∃ γ : A, γ.val.val a = b) ↔
      ∃ δ : B, δ.val.val (E.val a) = E.val b := by
  constructor
  · rintro ⟨γ, hγ⟩
    have hm : (MulAut.conj E) γ.val ∈ B := by
      change (MulAut.conj E) γ.val ∈ B.toSubgroup
      rw [← hc]
      exact ⟨γ.val, γ.property, rfl⟩
    refine ⟨⟨(MulAut.conj E) γ.val, hm⟩, ?_⟩
    change E.val (γ.val.val (E.val.symm (E.val a))) = E.val b
    rw [E.val.symm_apply_apply, hγ]
  · rintro ⟨δ, hδ⟩
    have hm : δ.val ∈ A.toSubgroup.map (MulAut.conj E).toMonoidHom := by
      rw [hc]
      exact δ.property
    obtain ⟨γ, hγ, heq⟩ := hm
    refine ⟨⟨γ, hγ⟩, E.val.injective ?_⟩
    rw [← heq] at hδ
    change E.val (γ.val (E.val.symm (E.val a))) = E.val b at hδ
    simpa only [E.val.symm_apply_apply] using hδ

/-- Full translation coordinates for conjugate limit groups have the same
horizontal-level relation after the limiting automorphism. -/
theorem translation_coordinate_levels_under_conjugacy
    (A B : ClosedSubgroup DiscAut) (E : DiscAut)
    (hc : A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup)
    (φ ψ : unitDisc → ℂ) (hφinj : Injective φ) (hψinj : Injective ψ)
    (hφtrans : ∀ γ : A, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hφfull : ∀ t : ℝ, ∃ γ : A, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hψtrans : ∀ γ : B, ∃ t : ℝ, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : B, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (a b : unitDisc) :
    (φ a).im = (φ b).im ↔ (ψ (E.val a)).im = (ψ (E.val b)).im := by
  exact (imaginary_eq_iff_translation_orbit A φ hφinj hφtrans hφfull a b).trans
    ((disc_orbit_relation_conjugacy A B E hc a b).trans
      (imaginary_eq_iff_translation_orbit B ψ hψinj hψtrans hψfull (E.val a) (E.val b)).symm)

end MCWDClassification
