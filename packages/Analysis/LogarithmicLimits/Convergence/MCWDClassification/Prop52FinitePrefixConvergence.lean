module
public import MCWDClassification.Prop52PublicFamilyScaledOrbitLimit

@[expose] public section
open Set Function Filter
open scoped Topology Uniformity
namespace MCWDClassification

/-- Removing the finite prefix used by the actual minimizing-generator
construction preserves local uniform convergence. This reuses the exact
Mathlib natural-shift filter equality; it does not change the source system. -/
theorem prop52_locallyUniform_nat_add_iff
    {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (f : ℕ → X → Y) (g : X → Y) (M : ℕ) :
    TendstoLocallyUniformly (fun n => f (n+M)) g atTop ↔
      TendstoLocallyUniformly f g atTop := by
  constructor
  · intro h V hV x
    obtain ⟨T,hT,hTU⟩ := h V hV x
    refine ⟨T,hT,?_⟩
    rw [← map_add_atTop_eq_nat M,eventually_map]
    exact hTU
  · intro h V hV x
    obtain ⟨T,hT,hTU⟩ := h V hV x
    exact ⟨T,hT,(tendsto_add_atTop_nat M).eventually hTU⟩
end MCWDClassification
