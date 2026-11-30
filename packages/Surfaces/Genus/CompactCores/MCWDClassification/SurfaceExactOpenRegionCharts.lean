module
public import MCWDClassification.ClosedHalfSpaceCharts

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- An open-region homeomorphism gives a partial chart with exactly
those source and target regions, retaining its coordinate on the source. -/
theorem exists_partial_chart_with_exact_regions
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (W : Set X) (hW : IsOpen W) (T : Set Y) (hT : IsOpen T)
    (h : W ≃ₜ T) (w : W) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = W ∧ e.target = T ∧ ∀ z : W, e z.val = (h z : Y) := by
  let iW := (⟨W,hW⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨w⟩
  let iT := (⟨T,hT⟩ : TopologicalSpace.Opens Y).openPartialHomeomorphSubtypeCoe ⟨h w⟩
  let e := iW.symm.trans (h.toOpenPartialHomeomorph.trans iT)
  refine ⟨e,?_,?_,?_⟩
  · ext x
    simp [e,iW,iT]
  · ext y
    simp [e,iW,iT]
  · intro z
    have hi : iW.symm z.val = z := iW.left_inv (mem_univ z)
    change iT (h (iW.symm z.val)) = (h z : Y)
    rw [hi]
    rfl

end MCWDClassification
#print axioms MCWDClassification.exists_partial_chart_with_exact_regions
