module
public import MCWDClassification.ProperSurfacePreimageComponents
public import MCWDClassification.CompactSurfaceCriticalPoints
public import MCWDClassification.ProperHolomorphicMaps
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
namespace MCWDClassification

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) 1 N]

/-- Properness and the existing compact critical-point theorem give finitely
many critical values over each compact target region, for arbitrary
Riemann surfaces. -/
theorem finite_surface_critical_values_over_compact_of_proper
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (K : Set N) (hK : IsCompact K) :
    (K ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}).Finite := by
  have hcrit := finite_surface_critical_points_on_compact f hf ho
    (f ⁻¹' K) (hp.isCompact_preimage hK)
  apply (hcrit.image f).subset
  rintro y ⟨hyK, x, hx, rfl⟩
  exact ⟨x, ⟨hyK, hx⟩, rfl⟩

/-- The same local finiteness gives relative closedness of the actual
critical-value set in a locally compact target surface. -/
theorem isClosed_surface_critical_values_of_proper
    [T2Space N] [LocallyCompactSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) :
    IsClosed (f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}) := by
  let S := f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  have hc : IsClosed (K ∩ S) :=
    (finite_surface_critical_values_over_compact_of_proper f hf ho hp K hK).isClosed
  have hyB : y ∉ K ∩ S := fun h => hy h.2
  apply Filter.mem_of_superset (inter_mem hyK (hc.compl_mem_nhds hyB))
  intro z hz hzS
  exact hz.2 ⟨hz.1, hzS⟩

/-- The finite-component part of the finite target restriction, using the
proved finite fibres of the actual proper open holomorphic surface map. -/
theorem finite_components_of_proper_holomorphic_preimage
    [T2Space M] [T2Space N] [LocallyConnectedSpace M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hΩc : IsCompact (closure Ω)) (y : N) (hy : y ∈ Ω) :
    Finite (ConnectedComponents ↥(f ⁻¹' Ω)) ∧
      Nat.card (ConnectedComponents ↥(f ⁻¹' Ω)) ≤ Nat.card ↥(f ⁻¹' {y}) :=
  finite_components_of_proper_open_preimage f hp ho Ω hΩ hΩconn hΩc y hy
    (finite_fibre_of_proper_open_holomorphic hp ho hf y)

#print axioms finite_surface_critical_values_over_compact_of_proper
#print axioms isClosed_surface_critical_values_of_proper
#print axioms finite_components_of_proper_holomorphic_preimage
end MCWDClassification
