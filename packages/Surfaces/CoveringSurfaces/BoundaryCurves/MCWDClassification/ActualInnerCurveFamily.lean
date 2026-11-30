module
public import MCWDClassification.FiniteJordanFrontierActualRelativeCurves
public import MCWDClassification.ActualRelativeCurveCoverSeparator
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- OUTPUT data for literal constructed relative curves. No length, mean,
separator estimate or budget field occurs in this record. -/
structure ActualInnerCurveFamily (Ω B : Set ℂ) where
  index : Type
  finiteIndex : Fintype index
  curve : index → ActualRelativeCurve Ω
  carrier : index → Set ℂ
  carrier_jordan : ∀ i,TauCeti.IsJordanCurve (carrier i)
  carrier_frontier : ∀ i,carrier i ⊆ frontier B
  witness : ∀ i,OriginalJordanRelativeCurveWitness (carrier i) Ω (curve i)
  disjoint : ∀ i j,i ≠ j → Disjoint (curve i).relativeCarrier (curve j).relativeCarrier
  cover : (⋃ i,(curve i).relativeCarrier) = frontier B ∩ Ω

/-- Package the SAME literal Sigma family returned by the actual boundary
factory; its index, paths and original Jordan carriers are not reselected. -/
theorem actual_inner_curve_family_of_finite_jordan_data {Ω B : Set ℂ}
    (J : Finset (Set ℂ)) (hJcover : (⋃ C ∈ J,C) = frontier B)
    (hJ : ∀ C ∈ J,TauCeti.IsJordanCurve C)
    (Idx : J → Type) [inst : ∀ C,Fintype (Idx C)]
    (c : (Σ C : J,Idx C) → ActualRelativeCurve Ω)
    (hdis : ∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier)
    (hcover : (⋃ i,(c i).relativeCarrier) = frontier B ∩ Ω)
    (hwitness : ∀ i,OriginalJordanRelativeCurveWitness i.1.val Ω (c i)) :
    ∃ data : ActualInnerCurveFamily Ω B,
      data.index = (Σ C : J,Idx C) ∧ HEq data.curve c := by
  classical
  let data : ActualInnerCurveFamily Ω B := {
    index := (Σ C : J,Idx C)
    finiteIndex := inferInstance
    curve := c
    carrier := fun i => i.1.val
    carrier_jordan := fun i => hJ i.1.val i.1.property
    carrier_frontier := fun i y hy => hJcover ▸ mem_iUnion₂.mpr ⟨i.1.val,i.1.property,hy⟩
    witness := hwitness
    disjoint := hdis
    cover := hcover }
  exact ⟨data,rfl,HEq.rfl⟩

/-- The actual output cover DERIVES the qualitative separator. -/
theorem ActualInnerCurveFamily.separator {Ω B : Set ℂ}
    (data : ActualInnerCurveFamily Ω B) (hB : IsOpen B) :
    Ω \ (⋃ i,(data.curve i).relativeCarrier) ⊆ B ∪ (Ω \ closure B) :=
  actual_relative_curve_cover_separator hB data.curve data.cover
end MCWDClassification
