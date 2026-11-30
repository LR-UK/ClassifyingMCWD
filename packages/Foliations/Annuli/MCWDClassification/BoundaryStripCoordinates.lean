module
public import MCWDClassification.LogStripCoordinates
public import MCWDClassification.CommutingAffineCoordinates

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Strip coordinate centred at the second boundary fixed point. -/
def boundaryStrip (a : Circle) (x : ℝ) (z : ℂ) : ℂ :=
  Complex.log (boundaryCayley a z - (x : ℂ))

def boundaryStripInv (a : Circle) (x : ℝ) (w : ℂ) : ℂ :=
  boundaryCayleyInv a (Complex.exp w + (x : ℂ))

theorem boundaryCayley_sub_real_mem (a : Circle) (x : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : boundaryCayley a z - (x : ℂ) ∈ translationHalfPlane := by
  simpa [translationHalfPlane] using boundaryCayley_mapsTo a hz

theorem exp_add_real_mem (x : ℝ) {w : ℂ} (hw : w ∈ translationStrip Real.pi) :
    Complex.exp w + (x : ℂ) ∈ translationHalfPlane := by
  simpa [translationHalfPlane] using exp_strip_mapsTo hw

theorem boundaryStrip_mapsTo (a : Circle) (x : ℝ) :
    MapsTo (boundaryStrip a x) (ball (0 : ℂ) 1) (translationStrip Real.pi) :=
  fun _ hz => log_halfPlane_mapsTo (boundaryCayley_sub_real_mem a x hz)

theorem boundaryStripInv_mapsTo (a : Circle) (x : ℝ) :
    MapsTo (boundaryStripInv a x) (translationStrip Real.pi) (ball (0 : ℂ) 1) :=
  fun _ hw => boundaryCayleyInv_mapsTo a (exp_add_real_mem x hw)

theorem analyticOnNhd_boundaryStrip (a : Circle) (x : ℝ) :
    AnalyticOnNhd ℂ (boundaryStrip a x) (ball (0 : ℂ) 1) := by
  intro z hz
  change AnalyticAt ℂ (Complex.log ∘ (fun u => boundaryCayley a u - (x : ℂ))) z
  exact (analyticOnNhd_log_halfPlane _ (boundaryCayley_sub_real_mem a x hz)).comp (f := fun u : ℂ => boundaryCayley a u - (x : ℂ))
    ((analyticOnNhd_boundaryCayley a z hz).sub analyticAt_const)

theorem analyticOnNhd_boundaryStripInv (a : Circle) (x : ℝ) :
    AnalyticOnNhd ℂ (boundaryStripInv a x) (translationStrip Real.pi) := by
  intro w hw
  change AnalyticAt ℂ ((boundaryCayleyInv a) ∘ (fun u => Complex.exp u + (x : ℂ))) w
  exact (analyticOnNhd_boundaryCayleyInv a _ (exp_add_real_mem x hw)).comp (f := fun u : ℂ => Complex.exp u + (x : ℂ))
    (analyticAt_cexp.add analyticAt_const)

theorem boundaryStripInv_boundaryStrip (a : Circle) (x : ℝ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : boundaryStripInv a x (boundaryStrip a x z) = z := by
  unfold boundaryStripInv boundaryStrip
  rw [exp_log_halfPlane (boundaryCayley_sub_real_mem a x hz), sub_add_cancel,
    boundaryCayleyInv_boundaryCayley a hz]

theorem boundaryStrip_boundaryStripInv (a : Circle) (x : ℝ) {w : ℂ}
    (hw : w ∈ translationStrip Real.pi) : boundaryStrip a x (boundaryStripInv a x w) = w := by
  unfold boundaryStrip boundaryStripInv
  rw [boundaryCayley_boundaryCayleyInv a (exp_add_real_mem x hw),
    add_sub_cancel_right, log_exp_strip hw]

/-- The positive dilation action becomes a real translation on the strip. -/
theorem boundaryStrip_dilation_action (e : DiscAut) (a : Circle) (x s : ℝ)
    (hs : 0 < s)
    (he : ∀ z : unitDisc, boundaryCayley a (e.val z : ℂ) - (x : ℂ) =
      (s : ℂ) * (boundaryCayley a (z : ℂ) - (x : ℂ))) (z : unitDisc) :
    boundaryStrip a x (e.val z : ℂ) = boundaryStrip a x (z : ℂ) + (Real.log s : ℂ) := by
  unfold boundaryStrip
  rw [he z]
  exact log_positive_dilation hs (boundaryCayley_sub_real_mem a x z.property)

end MCWDClassification


