module
public import MCWDClassification.JordanSeamCutBoundaryIncidence
public import Schoenflies.TwoArcs
public import EremenkosConjecture.JordanBoundaryCompatibility
@[expose] public section
noncomputable section
open Set Schoenflies
namespace MCWDClassification

/-- Extend an ACTUAL connector spine through a subarc of the next original
Jordan boundary and the next physical proper cut. The joining boundary
subarc and the new injective spine are CONSTRUCTED from ordinary endpoint
incidences; no spanning-arc conclusion is supplied. -/
theorem connector_spine_extend_through_original_boundary
    {A C P : Set Plane} {a b c d : Plane}
    (hA : IsArcBetween A a b) (hC : TauCeti.IsJordanCurve C)
    (hb : b ∈ C) (hc : c ∈ C) (hbc : b ≠ c)
    (hAC : A ∩ C = {b}) (hP : IsArcBetween P c d)
    (hPC : P ∩ C = {c}) (hAP : Disjoint A P) :
    ∃ B : Set Plane,IsArcBetween B b c ∧ B ⊆ C ∧
      IsArcBetween ((A ∪ B) ∪ P) a d ∧ C ∩ ((A ∪ B) ∪ P) = B := by
  obtain ⟨B,E,hB,_,hBE,_⟩ := (schoenflies_jordan_of_tauCeti hC).two_arcs hb hc hbc
  have hBC : B ⊆ C := by rw [←hBE]; exact subset_union_left
  have hABmeet : ∀ z ∈ A,z ∈ B → z = b := by
    intro z hzA hzB
    exact mem_singleton_iff.mp (hAC ▸ ⟨hzA,hBC hzB⟩)
  have hAB : IsArcBetween (A ∪ B) a c := hA.concatenate hB hABmeet
  have hABP : ∀ z ∈ A ∪ B,z ∈ P → z = c := by
    intro z hz hzP
    rcases hz with hzA | hzB
    · exact False.elim (disjoint_left.mp hAP hzA hzP)
    · exact mem_singleton_iff.mp (hPC ▸ ⟨hzP,hBC hzB⟩)
  refine ⟨B,hB,hBC,hAB.concatenate hP hABP,?_⟩
  ext z
  constructor
  · rintro ⟨hzC,(hzA | hzB) | hzP⟩
    · have he : z = b := mem_singleton_iff.mp (hAC ▸ ⟨hzA,hzC⟩)
      exact he.symm ▸ hB.left_mem
    · exact hzB
    · have he : z = c := mem_singleton_iff.mp (hPC ▸ ⟨hzP,hzC⟩)
      exact he.symm ▸ hB.right_mem
  · intro hz
    exact ⟨hBC hz,Or.inl (Or.inr hz)⟩

/-- CLOSE an ACTUAL spine using fresh endpoints on its TWO original end
boundaries. The original cut spine and closing cut are retained literally;
two boundary subarcs are selected and existing two-arc concatenation
constructs ONE Jordan seam containing EVERY physical cut of the spine.
This is a necessary construction step, not yet a finite q-spine selector. -/
theorem connector_spine_close_through_two_original_boundaries
    {A C D P : Set Plane} {a b c d : Plane}
    (hA : IsArcBetween A a b) (hC : TauCeti.IsJordanCurve C) (hD : TauCeti.IsJordanCurve D)
    (hCD : Disjoint C D) (hb : b ∈ C) (hc : c ∈ C) (hbc : b ≠ c)
    (ha : a ∈ D) (hd : d ∈ D) (hda : d ≠ a)
    (hAC : A ∩ C = {b}) (hAD : A ∩ D = {a})
    (hP : IsArcBetween P c d) (hPC : P ∩ C = {c}) (hPD : P ∩ D = {d})
    (hAP : Disjoint A P) :
    ∃ B E : Set Plane,IsArcBetween B b c ∧ B ⊆ C ∧ IsArcBetween E d a ∧ E ⊆ D ∧
      TauCeti.IsJordanCurve (((A ∪ B) ∪ P) ∪ E) ∧
      (((A ∪ B) ∪ P) ∪ E) ⊆ A ∪ P ∪ (C ∪ D) := by
  obtain ⟨B,hB,hBC,hSpine,_⟩ := connector_spine_extend_through_original_boundary
    hA hC hb hc hbc hAC hP hPC hAP
  obtain ⟨E,F,hE,_,hEF,_⟩ := (schoenflies_jordan_of_tauCeti hD).two_arcs hd ha hda
  have hED : E ⊆ D := by rw [←hEF]; exact subset_union_left
  have hMeet : ∀ z ∈ (A ∪ B) ∪ P,z ∈ E → z = a ∨ z = d := by
    intro z hz hzE
    have hzD := hED hzE
    rcases hz with (hzA | hzB) | hzP
    · exact Or.inl (mem_singleton_iff.mp (hAD ▸ ⟨hzA,hzD⟩))
    · exact False.elim (disjoint_left.mp hCD (hBC hzB) hzD)
    · exact Or.inr (mem_singleton_iff.mp (hPD ▸ ⟨hzP,hzD⟩))
  have hJordan := EremenkosConjecture.tauCeti_isJordanCurve_of_schoenflies
    (IsJordanCurve.of_two_arcs hSpine hE hMeet)
  refine ⟨B,E,hB,hBC,hE,hED,hJordan,?_⟩
  rintro z (((hzA | hzB) | hzP) | hzE)
  · exact Or.inl (Or.inl hzA)
  · exact Or.inr (Or.inl (hBC hzB))
  · exact Or.inl (Or.inr hzP)
  · exact Or.inr (Or.inr (hED hzE))

end MCWDClassification

