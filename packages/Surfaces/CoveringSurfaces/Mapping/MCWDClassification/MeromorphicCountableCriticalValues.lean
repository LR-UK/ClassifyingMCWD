module
public import MCWDClassification.MeromorphicSpherePreimages
public import MCWDClassification.ProperHolomorphicCriticalValues
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Actual critical values on any open regular domain are countable,
without properness. A compact SOURCE covering and the existing bounded
orbit project's finite local-critical-values theorem are reused. -/
theorem countable_criticalValues_on_regular_open
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ f.regularSet) :
    (MCWDClassification.planeCriticalValues f.representative U).Countable := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let K (n : ℕ) := (Subtype.val : U → ℂ) '' compactCovering U n
  have hKk (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ (U : Set ℂ) := by
    rintro x ⟨u, _, rfl⟩
    exact u.property
  have hfinite (n : ℕ) : (f.representative '' {z ∈ K n | deriv f.representative z = 0}).Finite := by
    apply AreaDeficit.finite_local_critical_values (hKk n)
      (f.analyticOnNhd_regularSet.mono ((hKU n).trans hU))
    intro z _ hc
    obtain ⟨c, he⟩ := hc.eventuallyEq_const
    have hez : f.representative z = c := he.self_of_nhds
    exact f.not_eventually_const hn z (he.mono (fun w hw => hw.trans hez.symm))
  have heq : MCWDClassification.planeCriticalValues f.representative U =
      ⋃ n, f.representative '' {z ∈ K n | deriv f.representative z = 0} := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzU, hzd⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨z, hzU⟩ : U)
      exact mem_iUnion.mpr ⟨n, z, ⟨⟨⟨z, hzU⟩, hn, rfl⟩, hzd⟩, rfl⟩
    · intro hy
      obtain ⟨n, z, ⟨hzK, hzd⟩, rfl⟩ := mem_iUnion.mp hy
      exact ⟨z, ⟨hKU n hzK, hzd⟩, rfl⟩
  rw [heq]
  exact countable_iUnion (fun n => (hfinite n).countable)

/-- In particular the actual forward Fatou restrictions have countable
critical-value sets even in the nonproper branch. -/
theorem forwardComponent_countable_criticalValues
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    (z : ℂ) (n : ℕ) :
    (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)).Countable := by
  apply f.countable_criticalValues_on_regular_open hn (f.forwardComponent z n)
  intro w hw
  exact f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0

end WanderingDynamics.PlaneMeromorphicMap
