module
public import MCWDClassification.Prop52MaximalRadialInterval
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The author's negatively oriented exponential is a genuine covering of
the punctured plane. This reuses Mathlib's complex exponential covering. -/
theorem prop52_negative_exponential_covering (t : ℝ) (ht : t ≠ 0) :
    IsCoveringMapOn (fun ζ : ℂ => translationExp t (-ζ)) {0}ᶜ := by
  let c : ℂ := -((2 * Real.pi / t : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.two_pi_pos.ne' ht))) Complex.I_ne_zero
  have heq : (fun ζ : ℂ => translationExp t (-ζ)) = Complex.exp ∘ Homeomorph.mulLeft₀ c hc := by
    funext ζ
    change Complex.exp ((((2 * Real.pi / t : ℝ) : ℂ) * Complex.I) * (-ζ)) = Complex.exp (c * ζ)
    congr 1
    dsimp [c]
    ring
  rw [heq]
  exact Complex.isCoveringMapOn_exp.comp_homeomorph (Homeomorph.mulLeft₀ c hc)

/-- The actual restriction of the negative exponential to the exact preimage
of the constructed maximal round region. -/
def prop52RoundExponentialProjection (Ω : Set ℂ) (t : ℝ) :
    ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) → prop52MaximalRoundRegion Ω :=
  (prop52MaximalRoundRegion Ω).restrictPreimage (fun ζ : ℂ => translationExp t (-ζ))

/-- The actual exponential preimage universally covers the exact maximal
round region. Its comparison with the full-coordinate preimage and its
analytic kernel limit remain separate. -/
theorem prop52_round_exponential_projection_universal
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∉ Ω)
    (h1 : (1 : ℂ) ∈ prop52RoundEnvelope Ω) (t : ℝ) (ht : 0 < t) :
    IsCoveringMap (prop52RoundExponentialProjection Ω t) ∧
      Surjective (prop52RoundExponentialProjection Ω t) ∧
      SimplyConnectedSpace ((fun ζ : ℂ => translationExp t (-ζ)) ⁻¹' prop52MaximalRoundRegion Ω) := by
  have hsub : prop52MaximalRoundRegion Ω ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw
    change w ∉ ({0} : Set ℂ)
    intro hw0
    exact h0 ((mem_singleton_iff.mp hw0) ▸ prop52_maximalRoundRegion_subset Ω hw)
  have hcov := ((prop52_negative_exponential_covering t ht.ne').mono hsub).isCoveringMap_restrictPreimage
  have hsurj : Surjective (prop52RoundExponentialProjection Ω t) := by
    intro w
    have hw := (prop52_maximal_round_negative_exponential_image Ω h0 t ht.ne').symm.subset w.property
    obtain ⟨ζ, hζ, hζw⟩ := hw
    exact ⟨⟨ζ, hζ⟩, Subtype.ext hζw⟩
  exact ⟨hcov, hsurj, prop52_maximal_round_negative_exponential_preimage_simplyConnected Ω hΩ h0 h1 t ht⟩
end MCWDClassification

