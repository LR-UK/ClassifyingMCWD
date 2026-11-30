module
/- Retained WanderingDynamics proof: Section07FatouSimpleConnectivity.lean, Apache-2.0.
The source transcendental hypothesis is replaced by exactly its used consequences:
entire differentiability and nonconstancy. No final wandering theorem assumes them beyond its actual map data.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.EntireFatouBoundaryPropagation
public import EremenkosConjecture.PlaneSimpleConnectivity

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-!
# Simple connectedness propagates from bounded Fatou components

For an entire map, the bounded-source consequence usually obtained from
Riemann--Hurwitz follows instead from connected frontiers and the planar
criterion for simple connectedness. The latter is supplied by the checked
Jordan/Schoenflies development. Baker's theorem is a separate, explicit
prerequisite in the final sequence theorem.
-/

open Set Metric Bornology WanderingDynamics WanderingDynamics.Paper
namespace MCWDClassification.EntireFatou
set_option autoImplicit false

/-- The bounded-source consequence of Riemann--Hurwitz needed for the
generic Theorem 7.2, proved here through boundary transport. -/
theorem entire_nonconstant_next_fatou_simplyConnected_of_bounded
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    {U V : Set ℂ}
    (hU : ComplexDynamics.IsFatouComponent f U)
    (hV : ComplexDynamics.IsFatouComponent f V)
    (hUb : IsBounded U) (hUc : IsSimplyConnected U)
    (hmap : MapsTo f U V) : IsSimplyConnected V := by
  obtain ⟨hc, hu⟩ := entire_nonconstant_next_fatou_compl_connected
    f hf hn hU hV hUb hUc hmap
  apply EremenkosConjecture.isSimplyConnected_of_unbounded_preconnected_complement
    (fatou_component_isOpen f V hV) _ hc.isPreconnected hu
  obtain ⟨z, hz, heq⟩ := hV
  rw [heq]
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

/-- Only Baker's boundedness input remains in the generic propagation
argument. The properness/Riemann--Hurwitz step is discharged unconditionally
for bounded Fatou components by the preceding theorem. -/
theorem later_fatou_components_simplyConnected_of_baker
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    (U : ℕ → Set ℂ)
    (hU : ∀ n, ComplexDynamics.IsFatouComponent f (U n))
    (hsc : IsSimplyConnected (U 0))
    (hforward : ∀ n (z : U 0), f^[n] (z : ℂ) ∈ U n)
    (hBaker : (∃ j, ¬ IsSimplyConnected (U j)) → ∀ i, IsBounded (U i)) :
    ∀ n, IsSimplyConnected (U n) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hbounded := hBaker ⟨j, hj⟩
  have hmaps := entire_nonconstant_mapsTo_fatou_component_sequence
    f hf hn U hU hforward
  have hscAll : ∀ n, IsSimplyConnected (U n) := by
    intro n
    induction n with
    | zero => exact hsc
    | succ n ih =>
      exact entire_nonconstant_next_fatou_simplyConnected_of_bounded
        f hf hn (hU n) (hU (n + 1)) (hbounded n) ih (hmaps n)
  exact hj (hscAll j)

end MCWDClassification.EntireFatou
