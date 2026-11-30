module
public import MCWDClassification.ProperSurfaceComponentEulerDefect
public import MCWDClassification.ProperSurfaceComponentBoundaryCovering

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric CategoryTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- Actual compact bordered data in the author's finite-target
Riemann-Hurwitz route: one connected source-component closure, its
positive degree, nonnegative finite fibre defect, original-core Euler
formula and matching count of actual geometric boundary components.
The retained regular value is chosen from the actual target domain.
No numerical genus formula or circle parametrization is assumed. -/
theorem exists_proper_surface_bordered_component_euler_data
    (k : Type) [Field k]
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)

    (x0 : M) (hx0 : f x0 ∈ Ω) :
    let C := connectedComponentIn (f ⁻¹' Ω) x0
    IsCompact (closure C) ∧ IsConnected (closure C) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure Ω)) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) (closure C)) ∧
      ∃ d R : ℕ, 0 < d ∧
        Finite (ConnectedComponents (frontier C)) ∧
        Nat.card (ConnectedComponents (frontier C)) ≤
          d * Nat.card (ConnectedComponents (frontier Ω)) ∧
        finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
        finiteHomologyType k (TopCat.of ↥(closure C)) ∧
        eulerChar k (TopCat.of ↥(closure C)) =
          (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) - (R : ℤ) := by
  let B := closure Ω ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  have hB : B.Finite :=
    finite_surface_critical_values_over_compact_of_proper f hf ho hp (closure Ω) hcompact
  obtain ⟨a, haB, ha⟩ :=
    (dense_compl_finite_complex_charted_surface B hB).exists_mem_open hΩ hΩconn.nonempty
  have hareg (x : M) (hxa : f x = a) :
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
    intro hcrit
    exact haB ⟨subset_closure ha, x, hcrit, hxa⟩
  obtain ⟨F, d, R, _hFo, _haF, _hclΩ, _hFc, _hFconn, hdpos,
      hdegree, hY, hX, hEuler⟩ :=
    exists_proper_surface_component_original_core_euler_defect k f hf ho hp Ω hΩ hΩconn
      hcompact hboundary hfrontreg a ha hareg x0 hx0
  have hboundarydegree (y : N) (hy : y ∈ frontier Ω) :
      Nat.card {x : closure (connectedComponentIn (f ⁻¹' Ω) x0) // f x.val = y} = d := by
    have hyB : y ∉ B := by
      rintro ⟨_, x, hcrit, hxy⟩
      exact hfrontreg x (hxy ▸ hy) hcrit
    exact hdegree y ⟨hy.1, hyB⟩
  have hcount := surface_component_boundary_components_bound f hf ho hp Ω hΩ hcompact
    hboundary hfrontreg x0 hx0 d hboundarydegree
  obtain ⟨_hCo, hCc, hCcompact, hCcharts, _hCfin, _hCimage, _hCfront⟩ :=
    proper_preimage_component_compact_bordered_properties f hf ho hp Ω hΩ hΩconn hcompact
      hboundary hfrontreg x0 hx0
  exact ⟨hCcompact, hCc.closure,
    exists_chartedSpace_closure_of_boundary_halfplane_coordinates Ω hΩ hboundary,
    hCcharts, d, R, hdpos, hcount.1, hcount.2, hY, hX, hEuler⟩

#print axioms exists_proper_surface_bordered_component_euler_data
end MCWDClassification
