module
public import MCWDClassification.Prop52ShiftedStripPeriodBound
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A continuous real function avoiding0 on a preconnected set has its
negative sign fixed by one actual negative value. -/
theorem prop52_negative_on_preconnected_of_anchor
    (S : Set ℂ) (hS : IsPreconnected S) (f : ℂ → ℝ) (hf : ContinuousOn f S)
    (hne : ∀ ζ ∈ S, f ζ ≠ 0) (a : ℂ) (ha : a ∈ S) (hfa : f a < 0) :
    ∀ ζ ∈ S, f ζ < 0 := by
  intro ζ hζ
  by_contra! hh
  obtain ⟨w,hw,hew⟩ := hS.intermediate_value ha hζ hf
    (show (0 : ℝ) ∈ Icc (f a) (f ζ) from ⟨hfa.le,hh⟩)
  exact hne w hw hew
end MCWDClassification
