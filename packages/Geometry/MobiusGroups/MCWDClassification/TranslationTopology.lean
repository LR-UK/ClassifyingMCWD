module
public import MCWDClassification.TranslationParameters

@[expose] public section
open Set Metric Function Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Translation parameters vary continuously in the manuscript topology on
holomorphic disc automorphisms. Only continuity on the disc is needed. -/
theorem continuous_translationParameter (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) : Continuous (translationParameter φ) := by
  have hc : Continuous (fun γ : DiscAut => φ (γ.val discZero : ℂ)) :=
    hφ.comp_continuous (continuous_subtype_val.comp (continuous_discAut_eval discZero))
      (fun γ => (γ.val discZero).property)
  exact Complex.continuous_re.comp (hc.sub continuous_const)

/-- The inverse coordinate formula for a family of conjugate translations. -/
theorem translation_inverse_formula (φ : ℂ → ℂ) (γ : DiscAut) (t : ℝ)
    (ht : ∀ z : unitDisc, φ (γ.val z : ℂ) = φ (z : ℂ) + (t : ℂ))
    (z : unitDisc) : φ (γ.val.symm z : ℂ) = φ (z : ℂ) - (t : ℂ) := by
  have h := ht (γ.val.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- A continuously varying family of translations gives a continuously varying
family of disc automorphisms under the conformal coordinate change. Both the
forward and inverse maps are treated, as required by the compact-open model. -/
theorem continuous_translationFamily {T : Type*} [TopologicalSpace T]
    (φ ψ : ℂ → ℂ) (Ω : Set ℂ)
    (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) (hψ : ContinuousOn ψ Ω)
    (hmap : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hleft : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (γ : T → DiscAut) (t : T → ℝ) (ht : Continuous t)
    (hγ : ∀ u (z : unitDisc), φ ((γ u).val z : ℂ) = φ (z : ℂ) + (t u : ℂ)) :
    Continuous γ := by
  have hcoord : Continuous (fun p : T × unitDisc => φ (p.2 : ℂ)) :=
    hφ.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun p => p.2.property)
  have htime : Continuous (fun p : T × unitDisc => (t p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (ht.comp continuous_fst)
  have hf : Continuous (fun p : T × unitDisc => ((γ p.1).val p.2 : ℂ)) := by
    have he (p : T × unitDisc) :
        ψ (φ (p.2 : ℂ) + (t p.1 : ℂ)) = ((γ p.1).val p.2 : ℂ) := by
      rw [← hγ p.1 p.2]
      exact hleft _ ((γ p.1).val p.2).property
    have hm : ∀ p : T × unitDisc, φ (p.2 : ℂ) + (t p.1 : ℂ) ∈ Ω := by
      intro p
      rw [← hγ p.1 p.2]
      exact hmap ((γ p.1).val p.2).property
    exact (hψ.comp_continuous (hcoord.add htime) hm).congr he
  have hi : Continuous (fun p : T × unitDisc => ((γ p.1).val.symm p.2 : ℂ)) := by
    have he (p : T × unitDisc) :
        ψ (φ (p.2 : ℂ) - (t p.1 : ℂ)) = ((γ p.1).val.symm p.2 : ℂ) := by
      rw [← translation_inverse_formula φ (γ p.1) (t p.1) (hγ p.1) p.2]
      exact hleft _ ((γ p.1).val.symm p.2).property
    have hm : ∀ p : T × unitDisc, φ (p.2 : ℂ) - (t p.1 : ℂ) ∈ Ω := by
      intro p
      rw [← translation_inverse_formula φ (γ p.1) (t p.1) (hγ p.1) p.2]
      exact hmap ((γ p.1).val.symm p.2).property
    exact (hψ.comp_continuous (hcoord.sub htime) hm).congr he
  apply discAutMaps_isInducing.continuous_iff.mpr
  exact (ContinuousMap.continuous_of_continuous_uncurry (fun u => discAutForward (γ u))
    (hf.subtype_mk _)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun u => discAutInverse (γ u))
      (hi.subtype_mk _))

end MCWDClassification
