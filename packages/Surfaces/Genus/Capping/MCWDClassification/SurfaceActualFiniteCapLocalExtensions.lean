module
public import MCWDClassification.SurfaceFiniteCapComplement
public import MCWDClassification.SurfaceFiniteStageDiskLocalExtension
public import MCWDClassification.SurfaceCapExtensionAttachmentTransport

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification

/-- The specified closed-disk parametrization extends locally across every
rim point, with exact agreement and reverse patch membership detection.
This is local geometric input for the existing disk-shrinking proof. -/
def HasPrescribedDiskLocalExtensions
    {Y : Type*} [TopologicalSpace Y] (d : Metric.closedBall (0 : ℂ) 1 → Y) : Prop :=
  ∀ p : Circle, ∃ κ : OpenPartialHomeomorph ℂ Y,
    (p : ℂ) ∈ κ.source ∧
    (∀ v : Metric.closedBall (0 : ℂ) 1, v.val ∈ κ.source → κ v.val = d v) ∧
    (∀ v : Metric.closedBall (0 : ℂ) 1, d v ∈ κ.target → v.val ∈ κ.source)

namespace JordanTriangleAttachments

set_option backward.isDefEq.respectTransparency false in
/-- Retain the actual finite cap disks and their prescribed local rim
extensions throughout the full attachment chain. The extensions at each
new disk are constructed from the geometric boundary data; extensions at
older disks are transported through subsequent disjoint attachments. -/
theorem exists_finite_disjoint_closedDisks_with_local_extensions
    {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) (J : Finset (Set X))
    (hcover : (⋃ C ∈ J, C) = frontier S)
    (hJordan : ∀ C ∈ J, TauCeti.IsJordanCurve C)
    (hdisJ : ∀ C ∈ J, ∀ E ∈ J, C ≠ E → Disjoint C E)
    (hboundary : ∀ p ∈ frontier S, ∃ e : OpenPartialHomeomorph X ℂ,
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ 0 < (e x).re)
    {P : TopCat} {i : TopCat.of (closure S) ⟶ P} {L : List (Set (closure S))}
    (steps : JordanTriangleAttachments (TopCat.of (closure S)) P i L)
    (hL : ∀ D ∈ L, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E)
    (hN : L.Nodup) :
    ∃ D : Finset (Set P),
      (∀ A ∈ D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
        IsClosedEmbedding e ∧ range e = A ∧ HasPrescribedDiskLocalExtensions e) ∧
      (∀ A ∈ D, ∃ C ∈ L, A ∩ range i = i '' C) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      i '' (⋃ C ∈ L, C)ᶜ = (⋃ A ∈ D, A)ᶜ := by
  classical
  revert hL hN
  induction steps with
  | nil =>
    intro _ _
    refine ⟨∅,?_,?_,?_,?_⟩
    · intro A hA
      simp at hA
    · intro A hA
      simp at hA
    · intro A hA
      simp at hA
    · simp
  | @snoc Y i L previous C g hg himage ih =>
    intro hL hN
    let : T2Space Y := previous.t2Space
    let b : Y ⟶ attachSurfaceTriangle Y g := pushout.inr boundaryι g
    let a : TopCat.of (coordinateSet ℝ (Fin 3)) ⟶ attachSurfaceTriangle Y g :=
      pushout.inl boundaryι g
    have hb : IsClosedEmbedding b := attachSurfaceTriangle_core_isClosedEmbedding Y g
    have hi : IsClosedEmbedding i := previous.isClosedEmbedding
    have hdis : ∀ A ∈ L ++ [C], ∀ B ∈ L ++ [C], A ≠ B → Disjoint A B := by
      intro A hA B hB hAB
      obtain ⟨E,hE,rfl⟩ := hL A hA
      obtain ⟨F,hF,rfl⟩ := hL B hB
      have hEF : E ≠ F := fun heq =>
        hAB (congrArg (fun Z => (Subtype.val : closure S → X) ⁻¹' Z) heq)
      exact (hdisJ E hE F hF hEF).preimage (Subtype.val : closure S → X)
    have hLp : ∀ D ∈ L, ∃ E ∈ J, D = (Subtype.val : closure S → X) ⁻¹' E := by
      intro D hD
      exact hL D (List.mem_append.mpr (Or.inl hD))
    have hnot : C ∉ L := List.disjoint_singleton.mp hN.disjoint
    obtain ⟨E,hE,hCE⟩ := hL C (by simp)
    have hprior : ∀ D ∈ L, ∃ F ∈ J, E ≠ F ∧ D = (Subtype.val : closure S → X) ⁻¹' F := by
      intro D hD
      obtain ⟨F,hF,hDF⟩ := hLp D hD
      refine ⟨F,hF,?_,hDF⟩
      intro hEF
      apply hnot
      have hDC : D = C := hDF.trans
        ((congrArg (fun A => (Subtype.val : closure S → X) ⁻¹' A) hEF).symm.trans hCE.symm)
      exact hDC ▸ hD
    have himageE : range g = i '' ((Subtype.val : closure S → X) ⁻¹' E) :=
      himage.trans (congrArg (Set.image i) hCE)
    obtain ⟨D,hD,htrace,hpair,hcomp⟩ := ih hLp hN.of_append_left
    let D' : Finset (Set (attachSurfaceTriangle Y g)) :=
      insert (range a) (D.image (fun A => b '' A))
    have hnew : ∀ y, y ∈ ⋃ A ∈ D', A ↔
        y ∈ range a ∨ ∃ z ∈ ⋃ A ∈ D, A, b z = y := by
      intro y
      simp only [D',mem_iUnion,exists_prop,Finset.mem_insert,Finset.mem_image,
        mem_range]
      aesop
    have hB : (⋃ A ∈ L ++ [C], A) = (⋃ A ∈ L, A) ∪ C := by
      ext x
      simp only [mem_iUnion,exists_prop,List.mem_append,List.mem_singleton,mem_union]
      aesop
    have holdcapdis : ∀ A ∈ D, Disjoint A (range g) := by
      intro A hA
      obtain ⟨F,hF,hAF⟩ := htrace A hA
      have hFC : Disjoint F C := hdis F (List.mem_append.mpr (Or.inl hF))
        C (by simp) (fun heq => hnot (heq ▸ hF))
      apply Set.disjoint_left.mpr
      intro z hz hzg
      obtain ⟨x,hx,hixz⟩ := (Set.ext_iff.mp himage z).mp hzg
      have hztrace : z ∈ A ∩ range i := ⟨hz,⟨x,hixz⟩⟩
      obtain ⟨w,hw,hiwz⟩ := (Set.ext_iff.mp hAF z).mp hztrace
      have hwx : w = x := hi.injective (hiwz.trans hixz.symm)
      exact Set.disjoint_left.mp hFC (hwx ▸ hw) hx
    have hcapdis : ∀ A ∈ D, Disjoint (range a) (b '' A) := by
      intro A hA
      apply Set.disjoint_left.mpr
      rintro y hycap ⟨z,hz,hzy⟩
      have hzg : z ∈ range g :=
        (Set.ext_iff.mp (attachSurfaceTriangle_preimage_disk Y g hg.injective) z).mp
          (by
            change b z ∈ range a
            rw [hzy]
            exact hycap)
      exact Set.disjoint_left.mp (holdcapdis A hA) hz hzg
    refine ⟨D',?_,?_,?_,?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with hA | hA
      · subst A
        let d : Metric.closedBall (0 : ℂ) 1 → attachSurfaceTriangle Y g :=
          a ∘ surfaceTriangleDiskHomeomorph.symm
        have hd : IsClosedEmbedding d :=
          (attachSurfaceTriangle_disk_isClosedEmbedding Y g hg.injective).comp
            surfaceTriangleDiskHomeomorph.symm.isClosedEmbedding
        have hdr : range d = range a := by
          ext y
          constructor
          · rintro ⟨v,rfl⟩
            exact ⟨surfaceTriangleDiskHomeomorph.symm v,rfl⟩
          · rintro ⟨v,rfl⟩
            obtain ⟨z,rfl⟩ := surfaceTriangleDiskHomeomorph.symm.surjective v
            exact ⟨z,rfl⟩
        refine ⟨d,hd,hdr,?_⟩
        intro p
        obtain ⟨κ,hp,hagree,hdetect⟩ :=
          exists_local_extension_at_new_finite_boundary_circle S J hcover hJordan hdisJ hboundary
            E hE Y i L previous hprior g hg himageE
            (surfaceTriangleBoundaryCircleHomeomorph.symm p)
        refine ⟨κ,?_,?_,?_⟩
        · simpa only [surfaceTriangleBoundaryCircleHomeomorph.apply_symm_apply] using hp
        · intro v hv
          exact hagree v hv
        · intro v hv
          exact hdetect v hv
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨e,he,hrange,hloc⟩ := hD B hB
        refine ⟨b ∘ e,hb.comp he,?_,?_⟩
        · rw [Set.range_comp,hrange]
        · intro p
          obtain ⟨κ,hp,hagree,hdetect⟩ := hloc p
          have heaway : Disjoint (range e) (range g) := hrange.symm ▸ holdcapdis B hB
          exact local_disk_extension_after_disjoint_attachment Y g hg e heaway κ p hp hagree hdetect
    · intro A hA
      rcases Finset.mem_insert.mp hA with hA | hA
      · subst A
        refine ⟨C,by simp,?_⟩
        change range a ∩ range (b ∘ i) = (b ∘ i) '' C
        rw [Set.range_comp]
        have hsub : i '' C ⊆ range i := by
          rintro y ⟨x,_hx,rfl⟩
          exact ⟨x,rfl⟩
        calc
          range a ∩ (b '' range i) = b '' (range g ∩ range i) := by
            rw [← attachSurfaceTriangle_preimage_disk Y g hg.injective]
            exact (image_preimage_inter b (range i) (range a)).symm
          _ = b '' (i '' C) := by rw [himage,inter_eq_left.mpr hsub]
          _ = (b ∘ i) '' C := image_image b i C
      · obtain ⟨B,hBmem,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨E,hE,hBE⟩ := htrace B hBmem
        refine ⟨E,List.mem_append.mpr (Or.inl hE),?_⟩
        change (b '' B) ∩ range (b ∘ i) = (b ∘ i) '' E
        rw [Set.range_comp,← image_inter hb.injective,hBE,image_image]
        rfl
    · intro A hA B hBmem hAB
      rcases Finset.mem_insert.mp hA with hA | hA
      · subst A
        rcases Finset.mem_insert.mp hBmem with hBmem | hBmem
        · exact (hAB hBmem.symm).elim
        · obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hBmem
          exact hcapdis E hE
      · obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hA
        rcases Finset.mem_insert.mp hBmem with hBmem | hBmem
        · subst B
          exact (hcapdis E hE).symm
        · obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hBmem
          have hEF : E ≠ F := fun heq => hAB (congrArg (Set.image b) heq)
          apply Set.disjoint_left.mpr
          rintro y ⟨x,hx,hxy⟩ ⟨z,hz,hzy⟩
          have hxz : x = z := hb.injective (hxy.trans hzy.symm)
          exact Set.disjoint_left.mp (hpair E hE F hF hEF) hx (hxz.symm ▸ hz)
    · rw [hB]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hxB : x ∉ ⋃ A ∈ L, A := fun h => hx (Or.inl h)
        have hxC : x ∉ C := fun h => hx (Or.inr h)
        have hix : i x ∉ ⋃ A ∈ D, A :=
          (Set.ext_iff.mp hcomp (i x)).mp ⟨x,hxB,rfl⟩
        intro hy
        rcases (hnew _).mp hy with hycap | ⟨z,hz,hzy⟩
        · have hixg : i x ∈ range g :=
            (Set.ext_iff.mp (attachSurfaceTriangle_preimage_disk Y g hg.injective) (i x)).mp hycap
          obtain ⟨w,hw,hwi⟩ := (Set.ext_iff.mp himage (i x)).mp hixg
          exact hxC (hi.injective hwi ▸ hw)
        · have hzi : z = i x := hb.injective hzy
          exact hix (hzi ▸ hz)
      · intro hy
        have hycap : y ∉ range a := fun h => hy ((hnew y).mpr (Or.inl h))
        obtain ⟨z,hzg,hzy⟩ :=
          (Set.ext_iff.mp
            (attachSurfaceTriangle_image_compl_attaching_circle Y g hg.injective) y).mpr hycap
        have hzold : z ∉ ⋃ A ∈ D, A := by
          intro hz
          exact hy ((hnew y).mpr (Or.inr ⟨z,hz,hzy⟩))
        obtain ⟨x,hxB,hxz⟩ := (Set.ext_iff.mp hcomp z).mpr hzold
        refine ⟨x,?_,?_⟩
        · rintro (hx | hx)
          · exact hxB hx
          · apply hzg
            rw [himage]
            exact ⟨x,hx,hxz⟩
        · change b (i x) = y
          exact (congrArg b hxz).trans hzy


end JordanTriangleAttachments
end MCWDClassification
#print axioms MCWDClassification.HasPrescribedDiskLocalExtensions
#print axioms MCWDClassification.JordanTriangleAttachments.exists_finite_disjoint_closedDisks_with_local_extensions
