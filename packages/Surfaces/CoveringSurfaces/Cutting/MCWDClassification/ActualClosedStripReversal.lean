module
public import MCWDClassification.ActualAxisClosedStrips
public import MCWDClassification.RetainedAxisEdgeReversal
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Reversing an original edge preserves its ENTIRE actual closed strip,
including the SAME signed offset. -/
theorem axis_closed_strip_reverse
    (e : OpenPartialHomeomorph ℂ ℂ) (d a b h : ℝ) :
    axisClosedStrip e (-d) (-b) (-a) h = axisClosedStrip e d a b h := by
  ext z
  constructor
  · rintro ⟨⟨k,t⟩,hkt,rfl⟩
    refine ⟨(k,-t),⟨hkt.1,by linarith [hkt.2.2],by linarith [hkt.2.1]⟩,?_⟩
    simpa only [neg_neg] using (inverseAxisBank_neg_neg_param e d k (-t)).symm
  · rintro ⟨⟨k,t⟩,hkt,rfl⟩
    exact ⟨(k,-t),⟨hkt.1,by linarith [hkt.2.2],by linarith [hkt.2.1]⟩,
      inverseAxisBank_neg_neg_param e d k t⟩
end MCWDClassification
