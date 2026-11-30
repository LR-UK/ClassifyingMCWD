module
public import MCWDClassification.JordanWholeRealSpace

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- Ambient leaf-slice charts give real charts on the leaf subtype. -/
theorem real_chart_on_subtype_of_slice_homeomorph
    {X : Type*} [TopologicalSpace X] {L V : Set X} {W : Set ℝ}
    (hV : IsOpen V) (hW : IsOpen W) (h : ↥(L ∩ V) ≃ₜ W)
    (p : L) (hpV : p.val ∈ V) :
    ∃ e : OpenPartialHomeomorph L ℝ, p ∈ e.source := by
  let S : TopologicalSpace.Opens L := ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val⟩
  let T : TopologicalSpace.Opens ℝ := ⟨W, hW⟩
  let H : S ≃ₜ ↥(L ∩ V) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let i := S.openPartialHomeomorphSubtypeCoe ⟨⟨p, hpV⟩⟩
  let j := T.openPartialHomeomorphSubtypeCoe ⟨h (H ⟨p, hpV⟩)⟩
  let e := (i.symm.transHomeomorph (H.trans h)).trans j
  refine ⟨e, ?_⟩
  simp [e, i, j, S]
  exact hpV

end MCWDClassification


