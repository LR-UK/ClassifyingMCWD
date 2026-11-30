module
public import MCWDClassification.TranslationConvergence
public import MCWDClassification.DiscreteConjugates
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
open Set Metric Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A discrete affine group containing a contraction has no nontrivial translations.
This is the shrinking-conjugates step in the singleton-boundary classification. -/
theorem discrete_affine_translation_eq_one
    (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ w ∈ Ω, φ (ψ w) = w)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)
    (H : Subgroup DiscAut) [DiscreteTopology H] (e d : H) (s b t : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (he : ∀ z : unitDisc, φ (e.val.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hd : ∀ z : unitDisc, φ (d.val.val z : ℂ) = φ (z : ℂ) + (t : ℂ)) : d = 1 := by
  apply eq_one_of_discrete_conjugates_tendsto H e d
  apply tendsto_affine_conjugates Ω φ ψ hφ hψ hmφ hmψ hl hr ht e.val d.val s b t he hd
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const t

end MCWDClassification
