module
public import MCWDClassification.CompactifiedSequenceSelection
public import MCWDClassification.OnePointCountability
public import MCWDClassification.GeometricLimits
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section
open Set Function Topology TopologicalSpace Filter
noncomputable section
namespace MCWDClassification

/-- The paper's clauses force compactified convergence for nonempty terms:
every subsequence has a compactified convergent further subsequence, and
uniqueness of the geometric limit identifies that limit. -/
theorem geometric_implies_compactified {X : Type} [MetricSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {F : ℕ → Closeds X} {F₀ : Closeds X}
    (h : GeometricallyConverges (fun n => (F n : Set X)) (F₀ : Set X))
    (hne : ∀ n, (F n : Set X).Nonempty) :
    Tendsto (fun n => compactifyClosedSet (F n)) atTop (𝓝 (compactifyClosedSet F₀)) := by
  let := closedSetCompactification_secondCountable (X := X)
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, hφ, hnφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨L, ψ, hψ, ht⟩ := CompactSpace.tendsto_subseq
    (fun n => compactifyClosedSet (F (ns (φ n))))
  let D : Closeds X := decompactifyClosedSet L
  have hlim : Tendsto (fun n => compactifyClosedSet (F (ns (φ (ψ n)))))
      atTop (𝓝 (compactifyClosedSet D)) := by
    rw [show compactifyClosedSet D = L from compactify_decompactify L]
    exact ht
  have hgD := compactified_implies_geometric hlim (fun n => hne (ns (φ (ψ n))))
  have hgF := h.subsequence (hnφ.comp hψ)
  have hDF : D = F₀ := SetLike.coe_injective (hgD.unique hgF)
  have hL : L = compactifyClosedSet F₀ := by
    rw [← hDF]
    exact (compactify_decompactify L).symm
  refine ⟨φ ∘ ψ, ?_⟩
  simpa only [Function.comp_def, hL] using ht

/-- Exact comparison with the original sequential clauses for nonempty terms.
A compatible metric is chosen only inside the proof. -/
theorem compactified_iff_geometric {X : Type} [TopologicalSpace X]
    [MetrizableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {F : ℕ → Closeds X} {F₀ : Closeds X}
    (hne : ∀ n, (F n : Set X).Nonempty) :
    Tendsto (fun n => compactifyClosedSet (F n)) atTop (𝓝 (compactifyClosedSet F₀)) ↔
      GeometricallyConverges (fun n => (F n : Set X)) (F₀ : Set X) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact ⟨fun h => compactified_implies_geometric h hne,
    fun h => geometric_implies_compactified h hne⟩

end MCWDClassification

