module
public import MCWDClassification.TwoFixedPointCommutation
public import MCWDClassification.BoundaryCayleyAffine

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Fixed points transport through the closed-disc conjugation action. -/
theorem discAutClosed_conjugate_fixed (r e : DiscAut) (p : ClosedDisc)
    (he : discAutClosedSelfMap e p = p) :
    discAutClosedSelfMap (r⁻¹ * e * r) (discAutClosedSelfMap r⁻¹ p) =
      discAutClosedSelfMap r⁻¹ p := by
  rw [discAutClosedSelfMap_mul (r⁻¹ * e) r, discAutClosedSelfMap_mul r⁻¹ e,
    ← discAutClosedSelfMap_mul r r⁻¹, mul_inv_cancel, discAutClosedSelfMap_one, he]

/-- Automorphisms sharing two distinct boundary fixed points commute. -/
theorem discAut_commute_of_two_boundary_fixed_points (e f : DiscAut) (a : Circle)
    (q : ClosedDisc) (hq : (q : ℂ) ≠ (a : ℂ))
    (hea : discAutClosedSelfMap e ⟨a, by simp⟩ = ⟨a, by simp⟩)
    (hfa : discAutClosedSelfMap f ⟨a, by simp⟩ = ⟨a, by simp⟩)
    (heq : discAutClosedSelfMap e q = q) (hfq : discAutClosedSelfMap f q = q) :
    Commute e f := by
  let r := circleDiscAut a
  let p : ClosedDisc := ⟨a, by simp⟩
  let onePoint : ClosedDisc := ⟨1, by simp⟩
  have hr : discAutClosedSelfMap r onePoint = p := by
    apply Subtype.ext
    change discAutClosedMap (circleDiscAut a) onePoint = (a : ℂ)
    rw [circleDiscAut_closed]
    simp [onePoint]
  have hi (z : ClosedDisc) : discAutClosedSelfMap r (discAutClosedSelfMap r⁻¹ z) = z := by
    rw [← discAutClosedSelfMap_mul, mul_inv_cancel, discAutClosedSelfMap_one]
  have hp : discAutClosedSelfMap r⁻¹ p = onePoint := by
    apply (discAutClosedHomeomorph r).injective
    change discAutClosedSelfMap r (discAutClosedSelfMap r⁻¹ p) =
      discAutClosedSelfMap r onePoint
    rw [hi, hr]
  let q' := discAutClosedSelfMap r⁻¹ q
  have hq' : (q' : ℂ) ≠ 1 := by
    intro h
    have h' : q' = onePoint := Subtype.ext h
    have h'' := congrArg (discAutClosedSelfMap r) h'
    change discAutClosedSelfMap r (discAutClosedSelfMap r⁻¹ q) =
      discAutClosedSelfMap r onePoint at h''
    rw [hi, hr] at h''
    exact hq (congrArg (fun z : ClosedDisc => (z : ℂ)) h'')
  have hea' := discAutClosed_conjugate_fixed r e p hea
  have hfa' := discAutClosed_conjugate_fixed r f p hfa
  rw [hp] at hea' hfa'
  have hc := discAut_commute_of_fix_one_and_point (r⁻¹ * e * r) (r⁻¹ * f * r)
    (congrArg (fun z : ClosedDisc => (z : ℂ)) hea')
    (congrArg (fun z : ClosedDisc => (z : ℂ)) hfa') q' hq'
    (congrArg (fun z : ClosedDisc => (z : ℂ)) (discAutClosed_conjugate_fixed r e q heq))
    (congrArg (fun z : ClosedDisc => (z : ℂ)) (discAutClosed_conjugate_fixed r f q hfq))
  apply (Commute.conj_iff r⁻¹).mp
  simpa only [inv_inv] using hc

end MCWDClassification
