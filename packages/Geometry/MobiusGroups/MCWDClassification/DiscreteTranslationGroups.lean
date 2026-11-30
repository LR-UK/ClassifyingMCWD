module
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- The discrete real-subgroup step at source line 796. -/
theorem discrete_real_subgroup_isAddCyclic (H : AddSubgroup ℝ)
    [DiscreteTopology H] : IsAddCyclic H :=
  AddSubgroup.discrete_iff_addCyclic.mpr inferInstance

/-- A nontrivial discrete real translation subgroup is an infinite cyclic group,
with an actual additive isomorphism from the integers. -/
theorem discrete_real_subgroup_int_equiv (H : AddSubgroup ℝ)
    [DiscreteTopology H] (hne : H ≠ ⊥) : Nonempty (ℤ ≃+ H) := by
  let : IsAddCyclic H := discrete_real_subgroup_isAddCyclic H
  let : Nontrivial H := (AddSubgroup.nontrivial_iff_ne_bot H).mpr hne
  let : Infinite H := inferInstance
  exact ⟨intCyclicAddEquiv⟩

/-- The group-index step at source line 798. In particular it applies to a
nontrivial image subgroup of an infinite cyclic fundamental group. -/
theorem cyclic_subgroup_finiteIndex_of_ne_bot {G : Type*} [Group G] [IsCyclic G]
    (H : Subgroup G) (hne : H ≠ ⊥) : H.FiniteIndex := by
  constructor
  intro hzero
  apply hne
  apply le_antisymm _ bot_le
  apply IsCyclic.subgroup_le_iff_index_dvd.mpr
  rw [hzero]
  exact dvd_zero _

/-- Additive form for subgroups of discrete real translation groups. -/
theorem additive_cyclic_subgroup_finiteIndex_of_ne_bot {G : Type*}
    [AddGroup G] [IsAddCyclic G] (H : AddSubgroup G) (hne : H ≠ ⊥) : H.FiniteIndex := by
  constructor
  intro hzero
  apply hne
  apply le_antisymm _ bot_le
  apply IsAddCyclic.addSubgroup_le_iff_index_dvd.mpr
  rw [hzero]
  exact dvd_zero _

end MCWDClassification
