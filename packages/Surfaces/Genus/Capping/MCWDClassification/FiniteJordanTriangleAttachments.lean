module
public import MCWDClassification.SurfaceJordanTriangleAttachment
public import Mathlib.Data.List.Induction

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits Topology
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- A finite sequence of actual disk attachments, labelled by the original
circles in X. Each attaching map has exactly the current image of its labelled
circle as range. This records the gluing, rather than only its Euler count. -/
inductive JordanTriangleAttachments (X : TopCat) :
    (P : TopCat) → (X ⟶ P) → List (Set X) → Prop
  | nil : JordanTriangleAttachments X X (𝟙 X) []
  | snoc {P : TopCat} {i : X ⟶ P} {L : List (Set X)}
      (previous : JordanTriangleAttachments X P i L)
      (C : Set X) (g : TopCat.of (boundary (Fin 3)) ⟶ P)
      (hg : IsClosedEmbedding g) (himage : range g = i '' C) :
      JordanTriangleAttachments X (attachSurfaceTriangle P g)
        (i ≫ pushout.inr boundaryι g) (L ++ [C])

/-- Construct the finite labelled gluing on the prescribed actual circles,
retaining the original embedded carrier, compactness, Hausdorffness,
connectedness and the exact Euler increment. A surface-chart certificate is
not assumed or concluded here. -/
theorem exists_finite_jordan_triangle_attachments
    (X : TopCat) [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (L : List (Set X)) (hL : ∀ C ∈ L, TauCeti.IsJordanCurve C)
    (hX : finiteHomologyType ℚ X) :
    ∃ (P : TopCat) (i : X ⟶ P),
      JordanTriangleAttachments X P i L ∧
      IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
      finiteHomologyType ℚ P ∧ eulerChar ℚ P = eulerChar ℚ X + (L.length : ℤ) := by
  revert hL
  induction L using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨X, 𝟙 X, .nil, ?_, inferInstance, inferInstance, inferInstance, hX, ?_⟩
    · exact (Homeomorph.refl X).isClosedEmbedding
    · simp
  | append_singleton L C ih =>
    intro hL
    have hprev : ∀ D ∈ L, TauCeti.IsJordanCurve D := by
      intro D hD
      exact hL D (List.mem_append.mpr (Or.inl hD))
    obtain ⟨P,i,hsteps,hi,hPc,hPt,hPn,hPh,hPe⟩ := ih hprev
    let : CompactSpace P := hPc
    let : T2Space P := hPt
    let : ConnectedSpace P := hPn
    have hC : TauCeti.IsJordanCurve C := hL C (by simp)
    have himage : TauCeti.IsJordanCurve (i '' C) :=
      hC.image i.hom.continuous.continuousOn hi.injective.injOn
    obtain ⟨g,hg,hrange⟩ := exists_jordan_triangle_attachment_map P (i '' C) himage
    have hχ := finiteHomologyType_euler_attachSurfaceTriangle P g hPh
    refine ⟨attachSurfaceTriangle P g, i ≫ pushout.inr boundaryι g,
      .snoc hsteps C g hg hrange, ?_, compactSpace_attachSurfaceTriangle P g,
      attachSurfaceTriangle_t2Space P g hg.injective,
      connectedSpace_attachSurfaceTriangle P g, hχ.1, ?_⟩
    · exact (attachSurfaceTriangle_core_isClosedEmbedding P g).comp hi
    · rw [hχ.2,hPe]
      simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,add_assoc]

end MCWDClassification
#print axioms MCWDClassification.JordanTriangleAttachments
#print axioms MCWDClassification.exists_finite_jordan_triangle_attachments
