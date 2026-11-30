module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace MCWDClassification

/-- A continuous curve starting in an open set and ending outside it has
an actual first frontier point; its entire initial half-open segment stays
in the set. No local boundary chart is assumed. -/
theorem continuous_curve_first_exit_open
    {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (hγ : Continuous γ)
    {U : Set X} (hU : IsOpen U) {T : ℝ} (hT : 0 < T)
    (hstart : γ 0 ∈ U) (hend : γ T ∉ U) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ γ τ ∈ frontier U ∧
      ∀ t ∈ Ico (0 : ℝ) τ, γ t ∈ U := by
  let K : Set ℝ := Icc 0 T ∩ γ ⁻¹' Uᶜ
  have hKc : IsClosed K := isClosed_Icc.inter (hU.isClosed_compl.preimage hγ)
  have hKne : K.Nonempty := ⟨T,⟨hT.le,le_rfl⟩,hend⟩
  have hKb : BddBelow K := ⟨0,fun _ h => h.1.1⟩
  let τ := sInf K
  have hτK : τ ∈ K := hKc.csInf_mem hKne hKb
  have hτne : τ ≠ 0 := by
    intro heq
    apply hτK.2
    simpa only [heq] using hstart
  have hτ : 0 < τ := lt_of_le_of_ne hτK.1.1 hτne.symm
  have hbefore : ∀ t ∈ Ico (0 : ℝ) τ, γ t ∈ U := by
    intro t ht
    by_contra htU
    have htK : t ∈ K := ⟨⟨ht.1,ht.2.le.trans hτK.1.2⟩,htU⟩
    exact not_le_of_gt ht.2 (csInf_le hKb htK)
  have hτcl : τ ∈ closure (Ico (0 : ℝ) τ) := by
    rw [closure_Ico hτ.ne]
    exact ⟨hτ.le,le_rfl⟩
  have hmap : MapsTo γ (Ico (0 : ℝ) τ) U := hbefore
  have hτUcl : γ τ ∈ closure U := (hmap.closure_of_continuousOn hγ.continuousOn) hτcl
  exact ⟨τ,hτ,hτK.1.2,⟨hτUcl,fun h => hτK.2 (interior_subset h)⟩,hbefore⟩

end MCWDClassification
