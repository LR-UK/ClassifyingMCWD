module
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import all Mathlib.Analysis.InnerProductSpace.Basic
public import MCWDClassification.RealAnalyticCriticalValueSelection
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A regular level of a real analytic function meets a compact set in
finitely many points. This is used for actual intersections of the chart
circles chosen in the compact bordered-neighbourhood construction. -/
theorem finite_real_analytic_regular_level_on_compact
    (v : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K)
    (hv : ∀ t ∈ K, AnalyticAt ℝ v t)
    (c : ℝ) (hreg : ∀ t ∈ K, v t = c → deriv v t ≠ 0) :
    {t ∈ K | v t = c}.Finite := by
  let S := {t ∈ K | v t = c}
  have hvc : ContinuousOn v K := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hSc : IsClosed S := hvc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hScompact : IsCompact S := hK.of_isClosed_subset hSc (fun _ h => h.1)
  have hSd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    have hs := (hv t ht.1).hasStrictDerivAt.hasStrictFDerivAt_equiv (hreg t ht.1 ht.2)
    let e := hs.toOpenPartialHomeomorph v
    have hte : t ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
    refine ⟨e.source, e.open_source, ?_⟩
    ext u
    constructor
    · rintro ⟨hue, huS⟩
      apply mem_singleton_iff.mpr
      apply e.injOn hue hte
      change v u = v t
      rw [huS.2, ht.2]
    · intro hu
      have heq : u = t := hu
      subst u
      exact ⟨hte, ht⟩
  exact hScompact.finite hSd

#print axioms finite_real_analytic_regular_level_on_compact
end MCWDClassification
