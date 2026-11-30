module
public import MCWDClassification.HarmonicFactorAffine
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
open Set Function InnerProductSpace
noncomputable section
namespace MCWDClassification

/-- Construct the local factor alpha by reading v along a smooth section
of u. Equality of u-levels gives the factorisation, while the composition
rule supplies smoothness. This is the local-factor step at line 1135. -/
theorem exists_smooth_factor_of_level_fibres
    (u v : ℂ → ℝ) (V : Set ℂ) (I : Set ℝ) (s : ℝ → ℂ)
    (hm : MapsTo u V I) (hsmap : MapsTo s I V)
    (hsection : ∀ t ∈ I, u (s t) = t)
    (hv : ContDiffOn ℝ 2 v V) (hs : ContDiffOn ℝ 2 s I)
    (hlevels : ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y) :
    ∃ α : ℝ → ℝ, ContDiffOn ℝ 2 α I ∧ EqOn v (α ∘ u) V := by
  refine ⟨v ∘ s, hv.comp hs hsmap, ?_⟩
  intro x hx
  exact hlevels x hx (s (u x)) (hsmap (hm hx)) (hsection (u x) (hm hx)).symm

/-- A right-inverse section supplies the range surjectivity required by
the scalar affine argument; it is not an additional assumption on u. -/
theorem surjOn_of_local_section (u : ℂ → ℝ) (V : Set ℂ) (I : Set ℝ) (s : ℝ → ℂ)
    (hsmap : MapsTo s I V) (hsection : ∀ t ∈ I, u (s t) = t) : SurjOn u V I := by
  intro t ht
  exact ⟨s t, hsmap ht, hsection t ht⟩

/-- The forward affine-uniqueness argument from equal level fibres and a
smooth regular-point section. The factor alpha and its smoothness are now
constructed, not assumed; existence of the section is the remaining input. -/
theorem affine_relation_of_harmonic_levels_and_section
    (u v : ℂ → ℝ) (U V : Set ℂ) (I : Set ℝ) (s : ℝ → ℂ)
    (hU : IsPreconnected U) (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hI : IsOpen I) (hIc : IsConnected I) (hm : MapsTo u V I)
    (hsmap : MapsTo s I V) (hsection : ∀ t ∈ I, u (s t) = t)
    (hs : ContDiffOn ℝ 2 s I)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hlevels : ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y)
    (hreg : ∀ z ∈ V, fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    ∃ a b : ℝ, EqOn v (fun z => a * u z + b) U := by
  obtain ⟨α, hα, hfac⟩ := exists_smooth_factor_of_level_fibres u v V I s hm hsmap hsection
    (hv.contDiffOn.mono hVU) hs hlevels
  have hdα : DifferentiableOn ℝ α I := hα.differentiableOn (by norm_num)
  have hdα' : DifferentiableOn ℝ (deriv α) I :=
    (hα.deriv_of_isOpen hI (m := 1) (by norm_num)).differentiableOn (by norm_num)
  exact affine_relation_of_local_harmonic_factor u v α U V I hU hV hVne hVU hI hIc hm
    (surjOn_of_local_section u V I s hsmap hsection) hu hv hdα hdα' hfac hreg

end MCWDClassification
