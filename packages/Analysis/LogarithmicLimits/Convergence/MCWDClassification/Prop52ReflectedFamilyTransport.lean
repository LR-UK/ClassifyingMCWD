module
public import MCWDClassification.Prop52ReflectedStripCoordinates

@[expose] public section
open Set Function Filter Topology Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Reflect the actual full normalised strip map and rescale its height.
The full-image, analytic, injective and origin normalisations are retained. -/
theorem prop52_reflected_full_strip_geometry (f : ℂ → ℂ) (H : ℝ) (hH : 0 < H)
    (ha : AnalyticOnNhd ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hz : f 0 = 0)
    (him : f '' ball (0 : ℂ) 1 = {w : ℂ | -1 < w.im ∧ w.im < H}) :
    AnalyticOnNhd ℂ (fun z => -f z / (H : ℂ)) (ball 0 1) ∧
      InjOn (fun z => -f z / (H : ℂ)) (ball 0 1) ∧
      -f 0 / (H : ℂ) = 0 ∧
      (fun z => -f z / (H : ℂ)) '' ball (0 : ℂ) 1 =
        {w : ℂ | -1 < w.im ∧ w.im < 1 / H} := by
  have hne : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  refine ⟨?_, ?_, by rw [hz]; simp, ?_⟩
  · intro z hz
    exact (ha z hz).neg.div analyticAt_const hne
  · intro z hz w hw heq
    apply hi hz hw
    have he := congrArg (fun v : ℂ => v * (H : ℂ)) heq
    simp only [div_mul_cancel₀ _ hne] at he
    exact neg_injective he
  · change ((fun w : ℂ => -w / (H : ℂ)) ∘ f) '' ball 0 1 = _
    rw [image_comp, him]
    exact prop52_reflect_normalized_strip_image H hH

end MCWDClassification
