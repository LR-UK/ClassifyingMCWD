module
public import MCWDClassification.SurfaceActualCapComplement
public import MCWDClassification.SurfaceFiniteAttachmentOpenPatches

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex
open DifferentialGeometry.Simplex DifferentialGeometry.Simplex.Attachment
namespace MCWDClassification
namespace JordanTriangleAttachments

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite filling contains a finite family of embedded closed
pairwise disjoint disks whose complement is exactly the original carrier
with its disjoint labelled attaching circles deleted. No assertion of
preservation of genus is made by this construction. -/
theorem exists_finite_disjoint_closedDisks_complement
    {X P : TopCat} [T2Space X] {i : X ⟶ P} {L : List (Set X)}
    (steps : JordanTriangleAttachments X P i L)
    (hN : L.Nodup)
    (hdis : ∀ C ∈ L, ∀ E ∈ L, C ≠ E → Disjoint C E) :
    ∃ D : Finset (Set P),
      (∀ A ∈ D, ∃ e : Metric.closedBall (0 : ℂ) 1 → P,
        IsClosedEmbedding e ∧ range e = A) ∧
      (∀ A ∈ D, ∃ C ∈ L, A ∩ range i = i '' C) ∧
      (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
      i '' (⋃ C ∈ L, C)ᶜ = (⋃ A ∈ D, A)ᶜ := by
  classical
  revert hN hdis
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
    intro hN hdis
    let : T2Space Y := previous.t2Space
    let b : Y ⟶ attachSurfaceTriangle Y g := pushout.inr boundaryι g
    let a : TopCat.of (coordinateSet ℝ (Fin 3)) ⟶ attachSurfaceTriangle Y g :=
      pushout.inl boundaryι g
    have hb : IsClosedEmbedding b := attachSurfaceTriangle_core_isClosedEmbedding Y g
    have hi : IsClosedEmbedding i := previous.isClosedEmbedding
    have hdisprev : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A B := by
      intro A hA B hB hAB
      exact hdis A (List.mem_append.mpr (Or.inl hA))
        B (List.mem_append.mpr (Or.inl hB)) hAB
    have hnot : C ∉ L := List.disjoint_singleton.mp hN.disjoint
    obtain ⟨D,hD,htrace,hpair,hcomp⟩ := ih hN.of_append_left hdisprev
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
    have hcapdis : ∀ A ∈ D, Disjoint (range a) (b '' A) := by
      intro A hA
      obtain ⟨E,hE,hAE⟩ := htrace A hA
      have hEC : Disjoint E C := hdis E (List.mem_append.mpr (Or.inl hE))
        C (by simp) (fun heq => hnot (heq ▸ hE))
      apply Set.disjoint_left.mpr
      rintro y hycap ⟨z,hz,hzy⟩
      have hzg : z ∈ range g :=
        (Set.ext_iff.mp (attachSurfaceTriangle_preimage_disk Y g hg.injective) z).mp
          (by
            change b z ∈ range a
            rw [hzy]
            exact hycap)
      obtain ⟨x,hx,hixz⟩ := (Set.ext_iff.mp himage z).mp hzg
      have hztrace : z ∈ A ∩ range i := ⟨hz,⟨x,hixz⟩⟩
      obtain ⟨w,hw,hiwz⟩ := (Set.ext_iff.mp hAE z).mp hztrace
      have hwx : w = x := hi.injective (hiwz.trans hixz.symm)
      exact Set.disjoint_left.mp hEC (hwx ▸ hw) hx
    refine ⟨D',?_,?_,?_,?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with hA | hA
      · subst A
        exact attachSurfaceTriangle_exists_closedDisk_embedding Y g hg.injective
      · obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨e,he,hrange⟩ := hD B hB
        refine ⟨b ∘ e,hb.comp he,?_⟩
        rw [Set.range_comp,hrange]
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
#print axioms MCWDClassification.JordanTriangleAttachments.exists_finite_disjoint_closedDisks_complement
