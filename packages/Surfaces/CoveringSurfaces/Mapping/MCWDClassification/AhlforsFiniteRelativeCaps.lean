module
public import MCWDClassification.AhlforsRelativeCapNesting
public import MCWDClassification.FiniteNestedFamily

@[expose] public section
noncomputable section
open Set
namespace MCWDClassification

/-- Relative disjointness of the filled caps is sufficient for iterative
removal; full closing chords may coincide outside the open domain. -/
theorem isPreconnected_sdiff_finite_relatively_disjoint_caps
    {I : Type*} (C : I → Set ℂ) (s : Finset I) :
    ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      (∀ i ∈ s,TauCeti.IsJordanCurve (C i)) →
      (∀ i ∈ s,IsConnected (U ∩ C i)) →
      (∀ i ∈ s,ComplexApproximation.fill (C i) \ C i ⊆ U) →
      (∀ i ∈ s,∀ j ∈ s,i ≠ j →
        Disjoint (U ∩ ComplexApproximation.fill (C i))
          (U ∩ ComplexApproximation.fill (C j))) →
      IsPreconnected (U \ ⋃ i ∈ s,ComplexApproximation.fill (C i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro U _ hcU _ _ _ _; simpa using hcU
  | @insert i s hi ih =>
    intro U hU hcU hC hUC hcap hdis
    have hm : ∀ j ∈ s,j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hii : i ∈ insert i s := Finset.mem_insert_self i s
    have hUne : U.Nonempty := (hUC i hii).nonempty.mono inter_subset_left
    let T := U \ ComplexApproximation.fill (C i)
    have hT : IsOpen T := hU.sdiff (ComplexApproximation.isClosed_fill (hC i hii).isClosed)
    have hcT : IsPreconnected T := isPreconnected_domain_sdiff_filled_jordan_cap
      hU ⟨hUne,hcU⟩ (hC i hii) (hUC i hii) (hcap i hii)
    have hji : ∀ j ∈ s,j ≠ i := fun j hj heq => hi (heq ▸ hj)
    have hTC : ∀ j ∈ s,T ∩ C j = U ∩ C j := by
      intro j hj
      apply Subset.antisymm
      · exact fun x hx => ⟨hx.1.1,hx.2⟩
      · intro x hx
        refine ⟨⟨hx.1,?_⟩,hx.2⟩
        exact fun hxi => disjoint_left.mp (hdis j (hm j hj) i hii (hji j hj))
          ⟨hx.1,ComplexApproximation.subset_fill _ hx.2⟩ ⟨hx.1,hxi⟩
    have hcapT : ∀ j ∈ s,ComplexApproximation.fill (C j) \ C j ⊆ T := by
      intro j hj x hx
      have hxU := hcap j (hm j hj) hx
      refine ⟨hxU,?_⟩
      exact fun hxi => disjoint_left.mp (hdis j (hm j hj) i hii (hji j hj))
        ⟨hxU,hx.1⟩ ⟨hxU,hxi⟩
    have hp := ih T hT hcT (fun j hj => hC j (hm j hj))
      (fun j hj => (hTC j hj).symm ▸ hUC j (hm j hj)) hcapT
      (fun j hj k hk hne => (hdis j (hm j hj) k (hm k hk) hne).mono
        (show T ∩ ComplexApproximation.fill (C j) ⊆ U ∩ ComplexApproximation.fill (C j)
          from fun _ hx => ⟨hx.1.1,hx.2⟩)
        (show T ∩ ComplexApproximation.fill (C k) ⊆ U ∩ ComplexApproximation.fill (C k)
          from fun _ hx => ⟨hx.1.1,hx.2⟩))
    convert hp using 1
    ext x
    simp only [T,Finset.mem_insert,iUnion_iUnion_eq_or_left,mem_sdiff,mem_union]
    tauto

/-- The actual exterior of finitely many attached caps is preconnected.
Only the relative boundary arcs are disjoint. If the exterior is nonempty,
its own point fixes the sides and proves relative nesting; maximal caps then
have the same union. No nesting or connected-exterior conclusion is assumed. -/
theorem isPreconnected_sdiff_finite_relative_jordan_caps
    (s : Finset (Set ℂ)) {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U)
    (hC : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hUC : ∀ C ∈ s,IsConnected (U ∩ C))
    (hcap : ∀ C ∈ s,ComplexApproximation.fill C \ C ⊆ U)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint (U ∩ C) (U ∩ D)) :
    IsPreconnected (U \ ⋃ C ∈ s,ComplexApproximation.fill C) := by
  classical
  by_cases hne : (U \ ⋃ C ∈ s,ComplexApproximation.fill C).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty
  obtain ⟨o,hoU,ho⟩ := hne
  have hoC : ∀ C ∈ s,o ∉ ComplexApproximation.fill C := by
    intro C hCs hx
    exact ho (mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hCs,hx⟩⟩)
  let K : Set ℂ → Set ℂ := fun C => U ∩ ComplexApproximation.fill C
  let q := s.image K
  have hfamily : ∀ A ∈ q,∀ B ∈ q,A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A hA B hB
    obtain ⟨C,hCs,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D,hDs,rfl⟩ := Finset.mem_image.mp hB
    by_cases heq : C = D
    · subst D; exact Or.inl Subset.rfl
    exact relative_jordan_fills_trichotomy hU hcU (hC C hCs) (hC D hDs)
      (hUC C hCs) (hUC D hDs) (hcap C hCs) (hcap D hDs)
      (hdis C hCs D hDs heq) hoU (hoC C hCs) (hoC D hDs)
  obtain ⟨t,htq,ht,hunion⟩ := exists_disjoint_subfamily_same_union q hfamily
  have hsel : ∀ A : ↥t,∃ C,C ∈ s ∧ K C = A.val := by
    intro A
    exact Finset.mem_image.mp (htq A.property)
  choose C hCs hCeq using hsel
  have hp := isPreconnected_sdiff_finite_relatively_disjoint_caps C Finset.univ U hU
    hcU.isPreconnected (fun A _ => hC (C A) (hCs A))
    (fun A _ => hUC (C A) (hCs A)) (fun A _ => hcap (C A) (hCs A)) (by
      intro A _ B _ hne
      change Disjoint (K (C A)) (K (C B))
      rw [hCeq A,hCeq B]
      exact ht A A.property B B.property (fun heq => hne (Subtype.ext heq)))
  have hselected : (⋃ A ∈ (Finset.univ : Finset ↥t),K (C A)) = ⋃₀ (t : Set (Set ℂ)) := by
    simp only [Finset.mem_univ,iUnion_true,hCeq]
    ext x
    simp only [mem_iUnion,mem_sUnion,Finset.mem_coe]
    constructor
    · rintro ⟨A,hx⟩; exact ⟨A,A.property,hx⟩
    · rintro ⟨A,hA,hx⟩; exact ⟨⟨A,hA⟩,hx⟩
  have horiginal : (⋃ D ∈ s,K D) = ⋃₀ (q : Set (Set ℂ)) := by
    ext x
    simp only [mem_iUnion,mem_sUnion,Finset.mem_coe]
    constructor
    · rintro ⟨D,hDs,hx⟩; exact ⟨K D,Finset.mem_image.mpr ⟨D,hDs,rfl⟩,hx⟩
    · rintro ⟨A,hA,hx⟩
      obtain ⟨D,hDs,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨D,hDs,hx⟩
  have hsame : (⋃ A ∈ (Finset.univ : Finset ↥t),K (C A)) = ⋃ D ∈ s,K D :=
    hselected.trans (hunion.trans horiginal.symm)
  have hdiff : (U \ ⋃ A ∈ (Finset.univ : Finset ↥t),ComplexApproximation.fill (C A)) =
      U \ ⋃ D ∈ s,ComplexApproximation.fill D := by
    have hh := congrArg (fun S : Set ℂ => U \ S) hsame
    have hnorm (S : Set ℂ) : U \ (U ∩ S) = U \ S := by
      ext x
      simp only [mem_sdiff,mem_inter_iff]
      tauto
    simpa only [K,← inter_iUnion,hnorm] using hh
  rwa [hdiff] at hp

end MCWDClassification
