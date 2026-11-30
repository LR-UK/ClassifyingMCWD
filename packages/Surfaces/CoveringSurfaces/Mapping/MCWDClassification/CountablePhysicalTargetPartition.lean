module
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
@[expose] public section
noncomputable section
open Set Function MeasureTheory
namespace MCWDClassification

/-- Lindelof selection and least encoded covering index CONSTRUCT a Borel,
disjoint PHYSICAL target partition subordinate to actual open chart domains.
The countable chosen index set may be empty. No partition or finite physical
edge graph is a premise. Actual target points, not source traces, are split. -/
theorem exists_countable_physical_target_chart_partition
    (Q : Set ℂ) (hQ : MeasurableSet Q) (U : Q → Set ℂ)
    (hU : ∀ y,IsOpen (U y)) (hpU : ∀ y : Q,y.val ∈ U y) :
    ∃ c : Set Q,c.Countable ∧ ∃ D : c → Set ℂ,
      (∀ i,MeasurableSet (D i)) ∧ (∀ i,D i ⊆ Q ∩ U i.val) ∧
      Pairwise (Disjoint on D) ∧ (⋃ i,D i) = Q := by
  classical
  obtain ⟨c,hc,hcover⟩ := (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover U hU (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hpU ⟨x,hx⟩⟩)
  let := hc.to_subtype
  let := Encodable.ofCountable c
  let V : c → Set ℂ := fun i => ⋃ j : c,if Encodable.encode j < Encodable.encode i then U j.val else ∅
  have hVo (i : c) : IsOpen (V i) := isOpen_iUnion (fun j => by
    split_ifs <;> first | exact hU j.val | exact isOpen_empty)
  let D : c → Set ℂ := fun i => (Q ∩ U i.val) \ V i
  have hDm (i : c) : MeasurableSet (D i) := (hQ.inter (hU i.val).measurableSet).diff (hVo i).measurableSet
  have hDs (i : c) : D i ⊆ Q ∩ U i.val := sdiff_subset
  have hDd : Pairwise (Disjoint on D) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have henc : Encodable.encode i ≠ Encodable.encode j := Encodable.encode_injective.ne hij
    rcases lt_or_gt_of_ne henc with hlt | hgt
    · apply hxj.2
      exact mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left hlt] using hxi.1.2⟩
    · apply hxi.2
      exact mem_iUnion.mpr ⟨j,by simpa only [ite_eq_left hgt] using hxj.1.2⟩
  have hDc : (⋃ i,D i) = Q := by
    apply Subset.antisymm
    · exact iUnion_subset (fun i => (hDs i).trans inter_subset_left)
    · intro x hx
      have hex : ∃ n : ℕ,∃ i : c,Encodable.encode i = n ∧ x ∈ U i.val := by
        obtain ⟨y,hyc,hxy⟩ := mem_iUnion₂.mp (hcover hx)
        exact ⟨Encodable.encode (⟨y,hyc⟩ : c),⟨y,hyc⟩,rfl,hxy⟩
      obtain ⟨i,hi,hxi⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨i,⟨hx,hxi⟩,?_⟩
      intro hxV
      obtain ⟨j,hxj⟩ := mem_iUnion.mp hxV
      by_cases hlt : Encodable.encode j < Encodable.encode i
      · have hxU : x ∈ U j.val := by simpa only [ite_eq_left hlt] using hxj
        have hmin := Nat.find_min' hex ⟨j,rfl,hxU⟩
        rw [← hi] at hmin
        exact (not_lt_of_ge hmin) hlt
      · simp only [ite_eq_right hlt,mem_empty_iff_false] at hxj
  exact ⟨c,hc,D,hDm,hDs,hDd,hDc⟩

end MCWDClassification


