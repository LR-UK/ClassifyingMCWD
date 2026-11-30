module
public import MCWDClassification.TwoSidedOpenRegionComponents

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Points that lie in the same component off every curve lie in the same
component off a finite disjoint family. The induction uses the local two-side
comparison on each previously formed open component. -/
theorem same_individual_curve_sides_implies_same_finite_component
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hgenus : SurfaceGenusZero X) (s : Finset (Set X))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hplaque : ∀ C ∈ s, ∀ a ∈ C, ∀ V : Set X, IsOpen V → a ∈ V →
      ∃ P : TwoSidedCurvePlaque C a, P.neighborhood ⊆ V)
    (p q : X) (hp : ∀ C ∈ s, p ∉ C) (hq : ∀ C ∈ s, q ∉ C)
    (hsides : ∀ C ∈ s, q ∈ connectedComponentIn Cᶜ p) :
    q ∈ connectedComponentIn (⋃ C ∈ s, C)ᶜ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h : q ∈ connectedComponentIn (univ : Set X) p := by
        rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ q
      simpa using h
  | @insert C s hCs ih =>
      have hm : ∀ D ∈ s, D ∈ insert C s := fun D hD => Finset.mem_insert_of_mem hD
      have hCmem : C ∈ insert C s := Finset.mem_insert_self C s
      have hqold := ih (fun D hD => hJ D (hm D hD))
        (fun D hD E hE hne => hdis D (hm D hD) E (hm E hE) hne)
        (fun D hD => hplaque D (hm D hD))
        (fun D hD => hp D (hm D hD)) (fun D hD => hq D (hm D hD))
        (fun D hD => hsides D (hm D hD))
      let U : Set X := ⋃ D ∈ s, D
      let S : Set X := connectedComponentIn Uᶜ p
      have hpU : p ∈ Uᶜ := by
        intro h
        obtain ⟨D, hD, hpD⟩ := mem_iUnion₂.mp h
        exact hp D (hm D hD) hpD
      have hpS : p ∈ S := mem_connectedComponentIn hpU
      have hqS : q ∈ S := hqold
      have hclosed : IsClosed U := by
        exact isClosed_biUnion_finset (fun D hD => (hJ D (hm D hD)).isClosed)
      have hSopen : IsOpen S := hclosed.isOpen_compl.connectedComponentIn
      have hSconn : IsConnected S := isConnected_connectedComponentIn_iff.mpr hpU
      have hCU : C ⊆ Uᶜ := by
        intro x hxC hxU
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hxU
        have hne : C ≠ D := fun he => hCs (he.symm ▸ hD)
        exact disjoint_left.mp (hdis C hCmem D (hm D hD) hne) hxC hxD
      have hnew : (⋃ D ∈ insert C s, D) = C ∪ U := by
        ext x
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union, U]
      rw [hnew]
      by_cases hmeet : (C ∩ S).Nonempty
      · obtain ⟨a, haC, haS⟩ := hmeet
        have hCS : C ⊆ S := by
          have hs := (hJ C hCmem).isConnected.isPreconnected.subset_connectedComponentIn haC hCU
          have he : connectedComponentIn Uᶜ p = connectedComponentIn Uᶜ a := connectedComponentIn_eq haS
          change C ⊆ connectedComponentIn Uᶜ p
          rw [he]
          exact hs
        have hqSC : q ∈ connectedComponentIn (S \ C) p :=
          connectedComponentIn_open_sdiff_of_same_curve_side hgenus (hJ C hCmem)
            (hplaque C hCmem) hSopen hSconn hCS ⟨hpS, hp C hCmem⟩
            ⟨hqS, hq C hCmem⟩ (hsides C hCmem)
        have hsub : S \ C ⊆ (C ∪ U)ᶜ := by
          intro x hx hxu
          rcases hxu with hxC | hxU
          · exact hx.2 hxC
          · exact connectedComponentIn_subset Uᶜ p hx.1 hxU
        exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (show p ∈ S \ C from ⟨hpS, hp C hCmem⟩))
          ((connectedComponentIn_subset (S \ C) p).trans hsub)) hqSC
      · have hsub : S ⊆ (C ∪ U)ᶜ := by
          intro x hx hxu
          rcases hxu with hxC | hxU
          · exact hmeet ⟨x, hxC, hx⟩
          · exact connectedComponentIn_subset Uᶜ p hx hxU
        exact hSconn.isPreconnected.subset_connectedComponentIn hpS hsub hqS

/-- An original member of a finite disjoint family of regular Jordan curves
separates two points whenever the whole family separates them. This is the
abstract genus-zero counterpart of the existing planar separator. -/
theorem exists_regular_curve_separator_of_finite_family
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hgenus : SurfaceGenusZero X) (s : Finset (Set X))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hplaque : ∀ C ∈ s, ∀ a ∈ C, ∀ V : Set X, IsOpen V → a ∈ V →
      ∃ P : TwoSidedCurvePlaque C a, P.neighborhood ⊆ V)
    (p q : X) (hp : ∀ C ∈ s, p ∉ C) (hq : ∀ C ∈ s, q ∉ C)
    (hsep : q ∉ connectedComponentIn (⋃ C ∈ s, C)ᶜ p) :
    ∃ C ∈ s, q ∉ connectedComponentIn Cᶜ p := by
  by_contra hn
  push Not at hn
  exact hsep (same_individual_curve_sides_implies_same_finite_component
    hgenus s hJ hdis hplaque p q hp hq hn)

end MCWDClassification
