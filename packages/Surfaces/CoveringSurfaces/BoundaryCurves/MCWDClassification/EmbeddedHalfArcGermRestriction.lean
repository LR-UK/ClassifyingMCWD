module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Restricting an ACTUAL compact embedded initial arc to any positive
shorter parameter interval preserves its ambient set germ at the initial
point. The potentially returning tail is excluded by compactness. -/
theorem embedded_half_arc_initial_germ_eq
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (γ : ℝ → X) (p : X) (hc : ContinuousOn γ (Icc 0 1))
    (hi : InjOn γ (Icc 0 1)) (hzero : γ 0 = p)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 ↔ z ∈ γ '' Icc 0 a := by
  have hsub : Icc a (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le le_rfl
  have htail : IsClosed (γ '' Icc a 1) :=
    (isCompact_Icc.image_of_continuousOn (hc.mono hsub)).isClosed
  have hpnot : p ∉ γ '' Icc a 1 := by
    rintro ⟨t,ht,heq⟩
    have ht0 := hi (hsub ht) (left_mem_Icc.mpr zero_le_one) (heq.trans hzero.symm)
    exact (not_le_of_gt ha) (ht0 ▸ ht.1)
  filter_upwards [htail.isOpen_compl.mem_nhds hpnot] with z hz
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hta : t ≤ a := by
      by_contra h
      exact hz ⟨t,⟨(lt_of_not_ge h).le,ht.2⟩,rfl⟩
    exact ⟨t,⟨ht.1,hta⟩,rfl⟩
  · intro hzγ
    exact image_mono (Icc_subset_Icc le_rfl ha1) hzγ
end MCWDClassification
