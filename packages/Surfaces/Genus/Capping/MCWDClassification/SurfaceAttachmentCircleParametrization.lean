module
public import MCWDClassification.SurfaceJordanTriangleAttachment

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- Any actual embedded attaching map with the prescribed original
circle as image supplies its own compatible circle parametrization.
The local-chart argument therefore does not require a special choice
of attaching map in the finite construction. -/
theorem exists_circle_parametrization_of_actual_attachment
    {X Y : TopCat} (i : X ⟶ Y) (hi : IsEmbedding i)
    (C : Set X) (g : TopCat.of (boundary (Fin 3)) ⟶ Y)
    (hg : IsEmbedding g) (himage : range g = i '' C) :
    ∃ j : Circle ≃ₜ C,
      ∀ t : boundary (Fin 3), g t =
        i (j (surfaceTriangleBoundaryCircleHomeomorph t)).val := by
  let eg : boundary (Fin 3) ≃ₜ (i '' C) :=
    hg.toHomeomorph.trans (Homeomorph.setCongr himage)
  let ei : C ≃ₜ (i '' C) := hi.homeomorphImage C
  let j : Circle ≃ₜ C :=
    surfaceTriangleBoundaryCircleHomeomorph.symm.trans (eg.trans ei.symm)
  refine ⟨j,?_⟩
  intro t
  have h := congrArg Subtype.val (ei.apply_symm_apply (eg t))
  change i (ei.symm (eg t)).val = g t at h
  simpa only [j,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using h.symm

end MCWDClassification
#print axioms MCWDClassification.exists_circle_parametrization_of_actual_attachment
