module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
@[expose] public section
open Set MeasureTheory
namespace MCWDClassification

/-- Actual continuity on a measurable domain gives measurable relative
preimages of arbitrary Borel target pieces, without global measurability
of junk values outside that domain. -/
theorem continuousOn_measurable_relative_preimage
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (hS : MeasurableSet S) {F : X → Y} (hF : ContinuousOn F S)
    {T : Set Y} (hT : MeasurableSet T) : MeasurableSet (S ∩ F ⁻¹' T) := by
  have hm : Measurable (fun x : S => F x) := (continuousOn_iff_continuous_domRestrict.mp hF).measurable
  have hp : MeasurableSet ((fun x : S => F x) ⁻¹' T) := hm hT
  have hi := (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hp
  have heq : (Subtype.val : S → X) '' ((fun x : S => F x) ⁻¹' T) = S ∩ F ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,hF⟩
      exact ⟨⟨x,hx⟩,hF,rfl⟩
  exact heq ▸ hi

end MCWDClassification


