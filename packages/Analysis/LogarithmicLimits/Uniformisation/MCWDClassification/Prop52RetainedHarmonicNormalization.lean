module
public import MCWDClassification.Prop52AffineIntervalPolarity
public import MCWDClassification.Prop52ActualOrbitHeights

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The same retained full strip/half-plane coordinate takes imaginary
values arbitrarily close to its actual lower endpoint0. -/
theorem prop52_retained_imaginary_values_approach_zero
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (ε : ℝ) (hε : 0 < ε) : ∃ a : unitDisc, (c a).im < ε := by
  have hex : ∃ w ∈ A.domain, w.im < ε := by
    rcases A.domain_model with hD | ⟨height, hD⟩
    · refine ⟨⟨0, ε / 2⟩, ?_, ?_⟩
      · rw [hD]
        change 0 < ε / 2
        exact half_pos hε
      · change ε / 2 < ε
        linarith
    · have h0 := A.forward_maps (show (0 : ℂ) ∈ ball 0 1 by simp)
      rw [hD] at h0
      have hheight : 0 < height := lt_trans h0.1 h0.2
      let t : ℝ := min (ε / 2) (height / 2)
      have ht : 0 < t := lt_min (half_pos hε) (half_pos hheight)
      have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hth : t < height := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨⟨0, t⟩, ?_, htε⟩
      rw [hD]
      exact ⟨ht, hth⟩
  obtain ⟨w, hw, hwε⟩ := hex
  let a : unitDisc := ⟨A.inverse w, A.inverse_maps hw⟩
  have hca : c a = w := by
    rw [← A.coordinate_eq a]
    exact A.right_inverse w hw
  exact ⟨a, by rw [hca]; exact hwε⟩

/-- Full images and positivity determine the affine intercept in the
comparison with the SAME retained harmonic coordinate. Exactly one of
the two endpoint orientations gives a positive multiplicative factor. -/
theorem prop52_retained_strip_height_positive_or_reflected
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩}) :
    ∃ s : ℝ, 0 < s ∧
      ((∀ a : unitDisc, (c a).im = s * (boundaryStrip p (boundaryCayley p (q : ℂ)).re a).im) ∨
       (∀ a : unitDisc, (c a).im = s * (Real.pi - (boundaryStrip p (boundaryCayley p (q : ℂ)).re a).im))) := by
  let x := (boundaryCayley p (q : ℂ)).re
  let φ := boundaryStrip p x
  obtain ⟨α, β, hαβ⟩ := A.prop52_retained_harmonic_coordinate_affine_in_strip_height
    hc hgeom σ hσ p q hpq hfixed
  have hpos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < α * t + β := by
    intro t ht
    let w : ℂ := ⟨0, t⟩
    have hw : w ∈ translationStrip Real.pi := ht
    let a : unitDisc := ⟨boundaryStripInv p x w, boundaryStripInv_mapsTo p x hw⟩
    have hrel := hαβ a
    change (c a).im = α * (boundaryStrip p x (boundaryStripInv p x w)).im + β at hrel
    rw [boundaryStrip_boundaryStripInv p x hw] at hrel
    rw [← hrel]
    exact A.prop52_coordinate_im_pos a
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ioo (0 : ℝ) Real.pi, α * t + β < ε := by
    intro ε hε
    obtain ⟨a, ha⟩ := A.prop52_retained_imaginary_values_approach_zero ε hε
    refine ⟨(φ a).im, boundaryStrip_mapsTo p x a.property, ?_⟩
    rw [← hαβ a]
    exact ha
  rcases prop52_positive_affine_interval_polarity Real.pi α β Real.pi_pos hpos hsmall with h | h
  · refine ⟨α, h.1, Or.inl ?_⟩
    intro a
    simpa only [h.2, add_zero] using hαβ a
  · refine ⟨-α, neg_pos.mpr h.1, Or.inr ?_⟩
    intro a
    rw [hαβ a, h.2]
    ring

/-- After the derived endpoint-orientation choice, the normalised limiting
height agrees with the SAME retained harmonic ratio. The reflected option
is explicit; no normalisation or convergence equality is assumed. -/
theorem prop52_retained_normalized_strip_height_match
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : Circle) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {⟨p, by simp⟩, ⟨q, by simp⟩}) :
    let φ : ℂ → ℂ := boundaryStrip p (boundaryCayley p (q : ℂ)).re
    (∀ a : unitDisc, (φ a).im / (φ 0).im - 1 = (c a).im / (c discZero).im - 1) ∨
      (∀ a : unitDisc, (Real.pi - (φ a).im) / (Real.pi - (φ 0).im) - 1 =
        (c a).im / (c discZero).im - 1) := by
  obtain ⟨s, hs, h | h⟩ := A.prop52_retained_strip_height_positive_or_reflected
    hc hgeom σ hσ p q hpq hfixed
  · left
    intro a
    rw [h a, h discZero, mul_div_mul_left _ _ hs.ne']
    rfl
  · right
    intro a
    rw [h a, h discZero, mul_div_mul_left _ _ hs.ne']
    rfl

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
