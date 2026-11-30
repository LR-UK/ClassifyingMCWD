module
public import MCWDClassification.ProperHolomorphicRegularCovering
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Removing the actual critical values is open in the target. -/
theorem isOpen_regular_value_set_of_proper
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V)) :
    IsOpen ((Subtype.val : V → ℂ) ⁻¹' (planeCriticalValues f U)ᶜ) := by
  exact (isClosed_preimage_planeCriticalValues_of_proper U V hm hf hp).isOpen_compl

/-- Compact target exhaustion and compact-finiteness make the actual
critical-value set countable. No global finiteness is asserted here. -/
theorem countable_critical_values_in_target_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    ((Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U).Countable := by
  let : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have he : (Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U =
      ⋃ n : ℕ, compactCovering V n ∩ (Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact mem_iUnion.mpr ⟨n, hn, hy⟩
    · intro hy
      obtain ⟨n, _, hyc⟩ := mem_iUnion.mp hy
      exact hyc
  rw [he]
  exact countable_iUnion (fun n =>
    (finite_criticalValues_over_compact_of_proper_open U V hm hf hp ho
      (isCompact_compactCovering V n)).countable)

/-- All critical values already lie in the specified target, so the
plane-valued set is countable as well. -/
theorem countable_planeCriticalValues_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) : (planeCriticalValues f U).Countable := by
  have he : planeCriticalValues f U =
      (Subtype.val : V → ℂ) '' ((Subtype.val : V → ℂ) ⁻¹' planeCriticalValues f U) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxU, hxd⟩, hxz⟩
      have hzV : z ∈ V := hxz ▸ hm hxU
      exact ⟨⟨z, hzV⟩, ⟨x, ⟨hxU, hxd⟩, hxz⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [he]
  exact (countable_critical_values_in_target_of_proper_open U V hm hf hp ho).image Subtype.val

/-- Regular values are dense in the actual target. Mathlib's dense
complement of a countable plane set is applied in the open target chart. -/
theorem dense_regular_values_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    Dense ((Subtype.val : V → ℂ) ⁻¹' (planeCriticalValues f U)ᶜ) := by
  have hc := countable_planeCriticalValues_of_proper_open U V hm hf hp ho
  apply dense_iff_inter_open.mpr
  intro O hO hOne
  have hOc : IsOpen ((Subtype.val : V → ℂ) '' O) := V.isOpen.isOpenMap_subtype_val O hO
  obtain ⟨z, hzO, hzreg⟩ := (hc.dense_compl ℂ).inter_open_nonempty _ hOc (hOne.image Subtype.val)
  obtain ⟨y, hyO, rfl⟩ := hzO
  exact ⟨y, hyO, hzreg⟩

/-- With a nonempty source there is an actual regular target value, so
the regular-value finite-sheet assertion is nonvacuous. -/
theorem exists_regular_value_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) [Nonempty U]
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ y : V, (y : ℂ) ∉ planeCriticalValues f U := by
  let x : U := Classical.choice inferInstance
  let : Nonempty V := ⟨hm.restrict f U V x⟩
  exact (dense_regular_values_of_proper_open U V hm hf hp ho).nonempty

end MCWDClassification
