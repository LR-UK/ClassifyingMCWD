module
public import MCWDClassification.Prop52HyperbolicEndpointLabelling
public import MCWDClassification.BoundaryStripCoordinates

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The existing Cayley rational formula is continuous at every point
other than its boundary pole, including the second boundary endpoint. -/
theorem prop52_boundaryCayley_continuousAt_of_ne (a : Circle) (z : ℂ)
    (hz : z ≠ (a : ℂ)) : ContinuousAt (boundaryCayley a) z := by
  unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane
  apply (continuousAt_const.mul
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
  exact fun h => hz ((boundaryCayley_denominator_eq_zero_iff a z).mp h)

/-- Both boundary endpoints are sent to the real boundary of the
half-plane, away from the chosen pole. -/
theorem prop52_boundaryCayley_boundary_im_zero (a b : Circle) :
    (boundaryCayley a (b : ℂ)).im = 0 := by
  unfold boundaryCayley
  rw [RiemannDynamics.cayleyToHalfPlane_im]
  simp only [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul,
    one_pow, sub_self, zero_div]

/-- Extend the checked positive affine action to a second fixed endpoint
by continuity from the disc. Its real Cayley image is the affine centre. -/
theorem prop52_boundaryCayley_affine_centre_of_second_fixed
    (e : DiscAut) (a b : Circle) (hab : a ≠ b)
    (hb : discAutClosedMap e ⟨b, by simp⟩ = (b : ℂ))
    (s t : ℝ)
    (haff : ∀ z : unitDisc, boundaryCayley a (e.val z : ℂ) =
      (s : ℂ) * boundaryCayley a z + (t : ℂ)) :
    t = (1 - s) * (boundaryCayley a (b : ℂ)).re := by
  let bD : ClosedDisc := ⟨b, by simp⟩
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_discIntoClosedDisc bD)
  choose z hz using hv
  have hzc : Tendsto (fun n => discIntoClosedDisc (z n)) atTop (𝓝 bD) := by
    simpa only [hz] using ht
  have hzC : Tendsto (fun n => (z n : ℂ)) atTop (𝓝 (b : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hzc
  have heC : Tendsto (fun n => (e.val (z n) : ℂ)) atTop (𝓝 (b : ℂ)) := by
    have h := (discAutClosedMap e).continuous.continuousAt.tendsto.comp hzc
    change Tendsto (fun n => discAutClosedMap e (discIntoClosedDisc (z n))) atTop (𝓝 (discAutClosedMap e bD)) at h
    rw [show discAutClosedMap e bD = (b : ℂ) from hb] at h
    exact h.congr' (Eventually.of_forall (fun n => discAutClosedMap_agrees e (z n)))
  have hba : (b : ℂ) ≠ (a : ℂ) := fun h => hab (Subtype.ext h.symm)
  have hC := prop52_boundaryCayley_continuousAt_of_ne a b hba
  have hleft := hC.tendsto.comp heC
  have hright : Tendsto (fun n => (s : ℂ) * boundaryCayley a (z n) + (t : ℂ)) atTop
      (𝓝 ((s : ℂ) * boundaryCayley a (b : ℂ) + (t : ℂ))) :=
    (tendsto_const_nhds.mul (hC.tendsto.comp hzC)).add tendsto_const_nhds
  have heq : boundaryCayley a (b : ℂ) =
      (s : ℂ) * boundaryCayley a (b : ℂ) + (t : ℂ) :=
    tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall (fun n => (haff (z n)).symm)))
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  linarith

/-- The established strip coordinate associated to two actual fixed
endpoints converts the automorphism into a real translation. -/
theorem prop52_strip_translation_of_two_fixed_endpoints
    (e : DiscAut) (a b : Circle) (hab : a ≠ b)
    (ha : discAutClosedMap e ⟨a, by simp⟩ = (a : ℂ))
    (hb : discAutClosedMap e ⟨b, by simp⟩ = (b : ℂ)) :
    ∃ t : ℝ, ∀ z : unitDisc,
      boundaryStrip a (boundaryCayley a (b : ℂ)).re (e.val z : ℂ) =
        boundaryStrip a (boundaryCayley a (b : ℂ)).re z + (t : ℂ) := by
  obtain ⟨s, t, hs, haff⟩ := discAut_boundaryCayley_real_affine e a ha
  have hcentre := prop52_boundaryCayley_affine_centre_of_second_fixed e a b hab hb s t haff
  refine ⟨Real.log s, ?_⟩
  apply boundaryStrip_dilation_action e a (boundaryCayley a (b : ℂ)).re s hs
  intro z
  rw [haff z, hcentre]
  push_cast
  ring

end MCWDClassification
