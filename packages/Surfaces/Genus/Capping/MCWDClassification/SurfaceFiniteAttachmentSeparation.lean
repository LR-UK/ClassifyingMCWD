module
public import MCWDClassification.SurfaceFiniteAttachmentOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
namespace MCWDClassification
namespace JordanTriangleAttachments

/-- Every intermediate actual stage is Hausdorff, so its already
constructed chart neighbourhoods can be used at the next attachment. -/
theorem t2Space
    {X P : TopCat} [T2Space X] {i : X ⟶ P} {L : List (Set X)}
    (h : JordanTriangleAttachments X P i L) : T2Space P := by
  induction h with
  | nil => infer_instance
  | @snoc P i L previous C g hg himage ih =>
    let : T2Space P := ih
    exact attachSurfaceTriangle_t2Space P g hg.injective

end JordanTriangleAttachments
end MCWDClassification
#print axioms MCWDClassification.JordanTriangleAttachments.t2Space
