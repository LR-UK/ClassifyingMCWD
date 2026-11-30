module
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter
open scoped OnePoint
namespace MCWDClassification

/-- A closed connected noncompact subset remains connected after adjoining
infinity in the actual ambient one-point compactification. Reuse Mathlib's
connectedness of OnePoint and the proper inclusion of the closed subset. -/
theorem isClosed_isConnected_onePoint_closed_noncompact
    {X : Type*} [TopologicalSpace X] [T2Space X] {F : Set X}
    (hF : IsClosed F) (hFc : IsConnected F) (hFn : ¬ IsCompact F) :
    IsClosed (insert (∞ : OnePoint X) (((↑) : X → OnePoint X) '' F)) ∧
      IsConnected (insert (∞ : OnePoint X) (((↑) : X → OnePoint X) '' F)) := by
  have hclosed : IsClosed (insert (∞ : OnePoint X) (((↑) : X → OnePoint X) '' F)) := by
    apply (OnePoint.isClosed_iff_of_mem (mem_insert _ _)).mpr
    convert hF using 1
    ext x
    simp
  let : ConnectedSpace F := isConnected_iff_connectedSpace.mp hFc
  let : NoncompactSpace F := not_compactSpace_iff.mp (fun h =>
    hFn (isCompact_iff_compactSpace.mpr h))
  have hproper : Tendsto (Subtype.val : F → X) (coclosedCompact F) (coclosedCompact X) := by
    simpa only [Filter.coclosedCompact_eq_cocompact] using
      hF.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have hcontinuous : Continuous (OnePoint.map (Subtype.val : F → X)) :=
    OnePoint.continuous_map continuous_subtype_val hproper
  have hrange : range (OnePoint.map (Subtype.val : F → X)) =
      insert (∞ : OnePoint X) (((↑) : X → OnePoint X) '' F) := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      induction a using OnePoint.rec with
      | infty => exact mem_insert _ _
      | coe a => exact mem_insert_of_mem _ ⟨a.val, a.property, rfl⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨∞, rfl⟩
      · exact ⟨((⟨x, hx⟩ : F) : OnePoint F), rfl⟩
  refine ⟨hclosed, ?_⟩
  rw [← hrange]
  exact isConnected_range hcontinuous

end MCWDClassification
