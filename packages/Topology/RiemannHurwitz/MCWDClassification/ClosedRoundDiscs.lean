module
public import MCWDClassification.ClosedTopologicalDiscs

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- A positive-radius closed round disc, with its boundary, has the closed
 topological-disc structure used for the new critical-value hole. -/
theorem isClosedTopologicalDisc_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosedTopologicalDisc (closedBall c r) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z => z + c
      invFun := fun z => z - c
      left_inv := fun z => add_sub_cancel_right z c
      right_inv := fun z => sub_add_cancel z c
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.sub continuous_const }
  have he : e '' closedBall (0 : ℂ) r = closedBall c r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change dist (w + c) c ≤ r
      simpa only [dist_eq_norm, add_sub_cancel_right] using mem_closedBall_zero_iff.mp hw
    · intro hz
      refine ⟨z - c, ?_, ?_⟩
      · exact mem_closedBall_zero_iff.mpr (by simpa only [dist_eq_norm] using mem_closedBall.mp hz)
      · exact sub_add_cancel z c
  exact ⟨r, hr, ⟨(e.isEmbedding.homeomorphImage (closedBall (0 : ℂ) r)).trans
    (Homeomorph.setCongr he)⟩⟩

end MCWDClassification
