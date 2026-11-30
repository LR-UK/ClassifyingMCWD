module
public import MCWDClassification.ProperHolomorphicJordanPreimages

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The full preimage of a finite disjoint regular Jordan boundary family
under the actual proper holomorphic map is again a finite disjoint Jordan
family. The statement concerns the full preimage, not yet the boundary of
one selected preimage-domain component. -/
theorem finite_jordan_boundary_preimage_of_proper_open_holomorphic
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (s : Finset (Set ℂ))
    (hC : ∀ C ∈ s, TauCeti.IsJordanCurve C) (hCV : ∀ C ∈ s, C ⊆ V)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hreg : ∀ z ∈ U, f z ∈ ⋃ C ∈ s, C → deriv f z ≠ 0) :
    ∃ t : Finset (Set ℂ), (U : Set ℂ) ∩ f ⁻¹' (⋃ C ∈ s, C) = ⋃ A ∈ t, A ∧
      (∀ A ∈ t, TauCeti.IsJordanCurve A) ∧
      (∀ A ∈ t, ∀ B ∈ t, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ t, A ⊆ U := by
  classical
  revert hC hCV hdis hreg
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
  | @insert C s hCs ih =>
    intro hC hCV hdis hreg
    have hmemb (D : Set ℂ) (hDs : D ∈ s) : D ∈ insert C s := Finset.mem_insert_of_mem hDs
    have hCC : C ∈ insert C s := Finset.mem_insert_self C s
    obtain ⟨a, ha, haJ, had, haU⟩ :=
      finite_jordan_preimage_of_proper_open_holomorphic U V hm hf hp ho C
        (hC C hCC) (hCV C hCC)
        (fun z hz hzf => hreg z hz (mem_iUnion₂.mpr ⟨C, hCC, hzf⟩))
    obtain ⟨b, hb, hbJ, hbd, hbU⟩ := ih
      (fun D hDs => hC D (hmemb D hDs))
      (fun D hDs => hCV D (hmemb D hDs))
      (fun D hDs E hEs hne => hdis D (hmemb D hDs) E (hmemb E hEs) hne)
      (fun z hz hzf => by
        obtain ⟨D, hDs, hzD⟩ := mem_iUnion₂.mp hzf
        exact hreg z hz (mem_iUnion₂.mpr ⟨D, hmemb D hDs, hzD⟩))
    have hcross : ∀ A ∈ a, ∀ B ∈ b, Disjoint A B := by
      intro A hAa B hBb
      apply Set.disjoint_left.mpr
      intro z hzA hzB
      have hzC : f z ∈ C := by
        have hz : z ∈ ⋃ D ∈ a, D := mem_iUnion₂.mpr ⟨A, hAa, hzA⟩
        rw [← ha] at hz
        exact hz.2
      have hzS : f z ∈ ⋃ D ∈ s, D := by
        have hz : z ∈ ⋃ D ∈ b, D := mem_iUnion₂.mpr ⟨B, hBb, hzB⟩
        rw [← hb] at hz
        exact hz.2
      obtain ⟨D, hDs, hzD⟩ := mem_iUnion₂.mp hzS
      exact Set.disjoint_left.mp (hdis C hCC D (hmemb D hDs)
        (fun he => hCs (he.symm ▸ hDs))) hzC hzD
    refine ⟨a ∪ b, ?_, ?_, ?_, ?_⟩
    · have hP : (U : Set ℂ) ∩ f ⁻¹' (⋃ D ∈ insert C s, D) =
          ((U : Set ℂ) ∩ f ⁻¹' C) ∪ ((U : Set ℂ) ∩ f ⁻¹' (⋃ D ∈ s, D)) := by
        ext z
        simp only [Finset.mem_insert, mem_inter_iff, mem_preimage, mem_iUnion,
          exists_prop, mem_union]
        aesop
      rw [hP, ha, hb]
      ext z
      simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]
      aesop
    · intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact haJ A hA
      · exact hbJ A hA
    · intro A hA B hB hne
      rcases Finset.mem_union.mp hA with hA | hA <;>
        rcases Finset.mem_union.mp hB with hB | hB
      · exact had A hA B hB hne
      · exact hcross A hA B hB
      · exact (hcross B hB A hA).symm
      · exact hbd A hA B hB hne
    · intro A hA
      rcases Finset.mem_union.mp hA with hA | hA
      · exact haU A hA
      · exact hbU A hA

end MCWDClassification
