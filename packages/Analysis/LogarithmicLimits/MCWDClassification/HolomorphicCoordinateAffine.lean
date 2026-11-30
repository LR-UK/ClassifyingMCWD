module
public import MCWDClassification.CoverHarmonicUniqueness
public import MCWDClassification.PreferredLiftDistortion
public import MCWDClassification.TranslationCoordinateComparison

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Holomorphic disc coordinates with the same imaginary-level relation
differ by a nonzero real scaling and a complex translation. Harmonic affine
uniqueness determines the imaginary parts; holomorphic rigidity determines
the remaining complex constant. -/
theorem disc_holomorphic_affine_of_imaginary_levels
    (q s : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hs : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) s)
    (hn : ¬ ∃ c : ℂ, ∀ x, q x = c)
    (hl : ∀ x y, (q x).im = (q y).im ↔ (s x).im = (s y).im) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ x, s x = (a : ℂ) * q x + b := by
  have hv := mharmonicOn_of_cover_imaginary_descent identityDiscCover s hs
    (fun x => (s x).im) (fun _ => rfl)
  obtain ⟨a, c, hac⟩ := affine_relation_of_cover_imaginary_levels identityDiscCover q hq hn
    (fun x => (q x).im) (fun x => (s x).im) (fun _ => rfl) hv
    (fun x y h => (hl x y).mp h)
  have ha : a ≠ 0 := by
    intro ha
    apply hn
    apply disc_holomorphic_constant_of_im_constant q hq (q discZero).im
    intro x
    apply (hl x discZero).mpr
    simp only [hac, ha, zero_mul, zero_add]
  have hm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => (a : ℂ) * q x) :=
    ((show Differentiable ℂ (fun z : ℂ => (a : ℂ) * z) from
      differentiable_id.const_mul (a : ℂ)).mdifferentiable).comp hq
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => s x - (a : ℂ) * q x) := hs.sub hm
  have him : ∀ x, (s x - (a : ℂ) * q x).im = c := by
    intro x
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hac]
    ring
  obtain ⟨b, hb⟩ := disc_holomorphic_constant_of_im_constant
    (fun x => s x - (a : ℂ) * q x) hd c him
  refine ⟨a, b, ha, ?_⟩
  intro x
  exact (sub_eq_iff_eq_add.mp (hb x)).trans (add_comm _ _)

/-- Full holomorphic translation coordinates for conjugate limit groups
are related by the real-affine complex change preserving both foliations. -/
theorem translation_coordinates_affine_under_conjugacy
    (A B : ClosedSubgroup DiscAut) (E : DiscAut)
    (hc : A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup)
    (φ ψ : unitDisc → ℂ)
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hψhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ)
    (hφinj : Injective φ) (hψinj : Injective ψ)
    (hφtrans : ∀ γ : A, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hφfull : ∀ t : ℝ, ∃ γ : A, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hψtrans : ∀ γ : B, ∃ t : ℝ, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : B, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ)) :
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ ∀ x, ψ (E.val x) = (a : ℂ) * φ x + b := by
  apply disc_holomorphic_affine_of_imaginary_levels φ (ψ ∘ E.val)
    hφhol (hψhol.comp E.property.1)
  · rintro ⟨c, hconst⟩
    obtain ⟨γ, hγ⟩ := hφfull 1
    have h := congrArg Complex.re (hγ discZero)
    simp only [hconst, Complex.add_re, Complex.ofReal_re] at h
    linarith
  · exact translation_coordinate_levels_under_conjugacy A B E hc φ ψ
      hφinj hψinj hφtrans hφfull hψtrans hψfull
end MCWDClassification
