module
public import MCWDClassification.Prop52RoundAnnulusStripLift
public import MCWDClassification.Prop52WindingStabilityReuse

/-! Identify the ACTUAL constructed annular strip period with the winding
of its normalized core. This is an application of RD's existing log-lift
increment specification, not a new degree assumption. -/
@[expose] public section
open Set Metric Complex Function unitInterval
noncomputable section
namespace MCWDClassification
open RiemannDynamics

 theorem prop52_translationExp_add (t : ℝ) (z w : ℂ) :
    translationExp t (z+w) = translationExp t z * translationExp t w := by
  simp only [translationExp, mul_add, Complex.exp_add]

 theorem prop52_translationExp_one_pure_imaginary (q : ℝ) :
    translationExp 1 (⟨0,q⟩ : ℂ) = (Real.exp (-(2*Real.pi)*q) : ℂ) := by
  dsimp only [translationExp]
  simp only [div_one]
  have he : (((2*Real.pi : ℝ) : ℂ)*Complex.I)*(⟨0,q⟩ : ℂ) =
      ((-(2*Real.pi)*q : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he, ← Complex.ofReal_exp]

/-- The integral translation period of a strip lift equals the winding
of the ACTUAL normalized core loop at any interior source height. -/
theorem exists_normalized_core_loop_winding_eq_strip_period
    (f F : ℂ → ℂ) (H q : ℝ) (hq : 0 < q) (hqH : q < H)
    (hF : DifferentiableOn ℂ F (translationStrip H))
    (hcover : ∀ z ∈ translationStrip H, translationExp 1 (F z) = f (translationExp 1 z))
    (j : ℤ) (hper : ∀ z ∈ translationStrip H, F (z+1) = F z+(j : ℂ)) :
    ∃ γ : C(I, ℂ),
      (∀ t, γ t = f ((Real.exp (-(2*Real.pi)*q) : ℂ)*
        Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) / f (Real.exp (-(2*Real.pi)*q) : ℂ)) ∧
      windingNumber γ 0 = j := by
  let z₀ : ℂ := ⟨0,q⟩
  have hz₀ : z₀ ∈ translationStrip H := ⟨hq,hqH⟩
  have hp (t : I) : z₀+((t : ℝ) : ℂ) ∈ translationStrip H := by
    change 0 < (z₀+((t : ℝ) : ℂ)).im ∧ (z₀+((t : ℝ) : ℂ)).im < H
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using (show 0 < z₀.im ∧ z₀.im < H from hz₀)
  have hc : Continuous (fun t : I => F (z₀+((t : ℝ) : ℂ))) :=
    hF.continuousOn.comp_continuous (by fun_prop) hp
  let L : C(I, ℂ) := ⟨fun t => (2*Real.pi*Complex.I)*(F (z₀+((t : ℝ) : ℂ))-F z₀),
    continuous_const.mul (hc.sub continuous_const)⟩
  let γ : C(I, ℂ) := ⟨fun t => Complex.exp (L t), Complex.continuous_exp.comp L.continuous⟩
  have hL0 : L 0 = 0 := by simp [L]
  have hL1 : L 1 = 2*Real.pi*Complex.I*(j : ℂ) := by
    simp [L, hper z₀ hz₀]
  have he : Complex.exp (2*Real.pi*Complex.I*(j : ℂ)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨j, by ring⟩
  have hcl : γ 0 = γ 1 := by simp only [γ, ContinuousMap.coe_mk, hL0, hL1, Complex.exp_zero, he]
  have hne : ∀ t, γ t ≠ 0 := fun t => Complex.exp_ne_zero _
  refine ⟨γ, ?_, windingNumber_eq_integer_of_log_lift_increment γ L hcl hne ?_ j ?_⟩
  · intro t
    change Complex.exp ((2*Real.pi*Complex.I)*(F (z₀+((t : ℝ) : ℂ))-F z₀)) = _
    rw [mul_sub, Complex.exp_sub]
    have hTE (w : ℂ) : Complex.exp (2*Real.pi*Complex.I*w) = translationExp 1 w := by
      dsimp only [translationExp]
      congr 1
      push_cast
      ring
    simp only [hTE]
    rw [hcover _ (hp t), hcover _ hz₀, prop52_translationExp_add,
      prop52_translationExp_one_pure_imaginary]

  · intro t
    simp only [shiftedCurve, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_zero, γ,
      ContinuousMap.coe_mk]
  · rw [hL1,hL0,sub_zero]

end MCWDClassification


