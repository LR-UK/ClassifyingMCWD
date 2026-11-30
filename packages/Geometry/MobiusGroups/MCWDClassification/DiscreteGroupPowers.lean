module
public import MCWDClassification.FuchsianGroups
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- A closed discrete subgroup has only finitely many elements in any compact set. -/
theorem finite_subgroup_elements_in_compact {G : Type*} [Group G] [TopologicalSpace G]
    (H : ClosedSubgroup G) [DiscreteTopology H] {K : Set G} (hK : IsCompact K) :
    (Subtype.val ⁻¹' K : Set H).Finite := by
  exact (H.isClosed'.isClosedEmbedding_subtypeVal.isCompact_preimage hK).finite_of_discrete

/-- The elementary escape step used at line 490: powers of a nonidentity
 element in a torsion-free closed discrete group leave every compact set. -/
theorem torsionFree_discrete_exists_pow_outside {G : Type*} [Group G]
    [TopologicalSpace G] (H : ClosedSubgroup G) [DiscreteTopology H]
    (hH : IsTorsionFreeSubgroup H.toSubgroup) (g : H) (hg : g ≠ 1)
    {K : Set G} (hK : IsCompact K) :
    ∃ n : ℕ, ((g ^ n : H) : G) ∉ K := by
  by_contra h
  push Not at h
  have hf := finite_subgroup_elements_in_compact H hK
  have hi : (Set.range (fun n : ℕ => (g ^ n : H))).Infinite :=
    Set.infinite_range_of_injective (torsionFreeSubgroup_pow_injective hH g hg)
  apply hi (hf.subset ?_)
  rintro x ⟨n, rfl⟩
  exact h n

/-- Specialization to the exact hypotheses on the approximating groups in 2.9. -/
theorem fuchsian_exists_pow_outside (H : ClosedSubgroup DiscAut)
    (hH : IsTorsionFreeFuchsian H) (g : H) (hg : g ≠ 1)
    {K : Set DiscAut} (hK : IsCompact K) :
    ∃ n : ℕ, ((g ^ n : H) : DiscAut) ∉ K := by
  let : DiscreteTopology H := hH.1
  exact torsionFree_discrete_exists_pow_outside H hH.2 g hg hK

end MCWDClassification
