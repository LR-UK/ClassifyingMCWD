module
public import MCWDClassification.CompactSurfaceCriticalPoints
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Choose two scalar levels straddling a prescribed range which avoid
all critical values inside a compact target region of a proper map. -/
theorem exists_two_levels_avoiding_proper_critical_values
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (v : N → ℝ) (A : Set N) (hA : IsCompact A)
    (l a b r : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r) :
    ∃ c d : ℝ, l < c ∧ c < a ∧ b < d ∧ d < r ∧ c < d ∧
      ∀ x, f x ∈ A → (v (f x) = c ∨ v (f x) = d) →
        deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨c, hc, hcreg⟩ := exists_level_avoiding_compact_surface_critical_values f hf ho
    v (f ⁻¹' A) (hp.isCompact_preimage hA) l a hla
  obtain ⟨d, hd, hdreg⟩ := exists_level_avoiding_compact_surface_critical_values f hf ho
    v (f ⁻¹' A) (hp.isCompact_preimage hA) b r hbr
  refine ⟨c, d, hc.1, hc.2, hd.1, hd.2, lt_trans (lt_of_lt_of_le hc.2 hab) hd.1, ?_⟩
  intro x hx heq
  rcases heq with heq | heq
  · exact hcreg x hx heq
  · exact hdreg x hx heq

end MCWDClassification
