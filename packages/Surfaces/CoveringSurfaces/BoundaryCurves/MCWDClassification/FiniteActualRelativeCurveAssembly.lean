module
public import MCWDClassification.AhlforsActualRelativeCurves
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Literal Sigma assembly of finite per-carrier families. Every local
curve, path parameter and traversal remains unchanged; disjointness across
carriers follows from the ORIGINAL disjoint carriers. Empty families are
allowed. No final-family certificate is an input. -/
theorem finite_disjoint_relative_curve_families_sigma
    {Ω : Set ℂ} (J : Finset (Set ℂ))
    (hJ : ∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D)
    (I : J → Type) [∀ C,Fintype (I C)]
    (localCurve : ∀ C,I C → ActualRelativeCurve Ω)
    (hlocalDis : ∀ C,∀ i k : I C,i ≠ k →
      Disjoint (localCurve C i).relativeCarrier (localCurve C k).relativeCarrier)
    (hinside : ∀ C i,(localCurve C i).relativeCarrier ⊆ C.val)
    (hcover : ∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) :
    ∃ c : (Σ C : J,I C) → ActualRelativeCurve Ω,
      (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
      (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
      (⋃ z,(c z).relativeCarrier) = (⋃ C ∈ J,C) ∩ Ω ∧
      (∀ z,(c z).relativeCarrier ⊆ z.1.val) := by
  classical
  let c : (Σ C : J,I C) → ActualRelativeCurve Ω := fun z => localCurve z.1 z.2
  refine ⟨c,(fun _ _ => rfl),?_,?_,fun z => hinside z.1 z.2⟩
  · rintro ⟨C,i⟩ ⟨D,k⟩ hne
    by_cases hCD : C = D
    · subst D
      exact hlocalDis C i k (fun hik => hne (congrArg (Sigma.mk C) hik))
    · exact (hJ C.val C.property D.val D.property
        (fun h => hCD (Subtype.ext h))).mono (hinside C i) (hinside D k)
  · ext z
    constructor
    · intro hz
      obtain ⟨⟨C,i⟩,hz⟩ := mem_iUnion.mp hz
      have hzC : z ∈ C.val ∩ Ω := (hcover C) ▸ mem_iUnion.mpr ⟨i,hz⟩
      exact ⟨mem_iUnion₂.mpr ⟨C.val,C.property,hzC.1⟩,hzC.2⟩
    · rintro ⟨hz,hΩ⟩
      obtain ⟨C,hCJ,hzC⟩ := mem_iUnion₂.mp hz
      have hm : z ∈ ⋃ i,(localCurve ⟨C,hCJ⟩ i).relativeCarrier :=
        (hcover ⟨C,hCJ⟩).symm ▸ (show z ∈ C ∩ Ω from ⟨hzC,hΩ⟩)
      obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      exact mem_iUnion.mpr ⟨⟨⟨C,hCJ⟩,i⟩,hi⟩
end MCWDClassification
