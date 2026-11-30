module
public import MCWDClassification.OnePointClosedModel
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Function Topology TopologicalSpace
open scoped OnePoint
noncomputable section
namespace MCWDClassification

/-- A compact exhaustion supplies countably many neighbourhoods of infinity;
the finite points use the existing countable basis. -/
theorem onePoint_secondCountable_of_exhaustion {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] (K : CompactExhaustion X) :
    SecondCountableTopology (OnePoint X) := by
  let V : ℕ → Set (OnePoint X) := fun n => ((↑) '' K n)ᶜ
  let B : Set (Set (OnePoint X)) :=
    (fun U : Set X => (↑) '' U) '' countableBasis X ∪ Set.range V
  have hcount : B.Countable :=
    ((countable_countableBasis X).image _).union (countable_range V)
  have hb : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U hU
      rcases hU with ⟨W, hW, rfl⟩ | ⟨n, rfl⟩
      · exact OnePoint.isOpen_image_coe.mpr ((isBasis_countableBasis X).isOpen hW)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
    · intro x U hx hU
      induction x using OnePoint.rec with
      | infty =>
        have hcomp := ((OnePoint.isOpen_iff_of_mem hx).mp hU).2
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hcomp
        refine ⟨V n, Or.inr ⟨n, rfl⟩, ?_, ?_⟩
        · exact OnePoint.infty_notMem_image_coe
        · intro y hy
          induction y using OnePoint.rec with
          | infty => exact hx
          | coe y =>
            by_contra hny
            exact hy ⟨y, hn hny, rfl⟩
      | coe x =>
        have hop : IsOpen ((↑) ⁻¹' U : Set X) := hU.preimage OnePoint.continuous_coe
        obtain ⟨W, hW, hxW, hWU⟩ :=
          (isBasis_countableBasis X).exists_subset_of_mem_open hx hop
        refine ⟨(↑) '' W, Or.inl ⟨W, hW, rfl⟩, ⟨x, hxW, rfl⟩, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        exact hWU hz
  exact hb.secondCountableTopology hcount

/-- The compact closed-set model is second countable for locally compact,
second-countable Hausdorff spaces. -/
theorem closedSetCompactification_secondCountable {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (ClosedSetCompactification X) := by
  let : SecondCountableTopology (OnePoint X) :=
    onePoint_secondCountable_of_exhaustion (CompactExhaustion.choice X)
  let : SecondCountableTopology (Compacts (OnePoint X)) := inferInstance
  exact Subtype.secondCountableTopology {K : Compacts (OnePoint X) | (∞ : OnePoint X) ∈ K}

theorem closedSetCompactification_sequential {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    SequentialSpace (ClosedSetCompactification X) := by
  let := closedSetCompactification_secondCountable (X := X)
  infer_instance

end MCWDClassification


