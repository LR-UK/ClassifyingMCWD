module
/- Direct finite-target-core endpoint for the author's exhaustion step. -/
public import MCWDClassification.ProperSurfaceGenusZeroFiniteCore
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory
open scoped Manifold
namespace MCWDClassification

/-- Every constructed connected regular compact target core has
genus-zero open interior when the original proper-map source has genus zero. -/
theorem surfaceGenusZero_open_core_of_proper_genusZero_source
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [PreconnectedSpace M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (hgenus : SurfaceGenusZero M)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω, ∃ e : OpenPartialHomeomorph N ℂ,
      p ∈ e.source ∧ ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (x0 : M) (hx0 : f x0 ∈ Ω) : SurfaceGenusZero Ω := by
  classical
  obtain ⟨K, P, i, hcover, _hJordan, hdis, _hcount, steps, _hi, _hPc, hPt, hPn,
      hcharts, _hsecond, _hHP, _hpositive, _htop, hPg⟩ :=
    exists_genusZero_target_filling_of_proper_genusZero_source
      f hf ho hp hgenus Ω hΩ hΩconn hcompact hboundary hfrontreg x0 hx0
  let : T2Space P := hPt
  let : ConnectedSpace P := hPn
  let : ChartedSpace ℂ P := Classical.choice hcharts
  exact actual_open_interior_genusZero_of_filling_genusZero Ω hΩ K hcover hdis steps hPg

end MCWDClassification
#print axioms MCWDClassification.surfaceGenusZero_open_core_of_proper_genusZero_source
