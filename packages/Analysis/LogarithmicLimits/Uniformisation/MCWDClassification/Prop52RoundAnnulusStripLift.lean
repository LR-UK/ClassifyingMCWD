module
public import MCWDClassification.Prop52IntegerPeriodModulusBound
public import MCWDClassification.TranslationExponentialImage
public import MCWDClassification.OpenStripAnnulusCoordinate
public import TauCeti.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap

/-! Actual logarithmic strip lift of a holomorphic map between round
annuli. Existence and the integral period are proved by the reused branch
logarithm and covering uniqueness APIs. The period may be zero here;
essentiality must still rule this out for inclusion monotonicity. -/
@[expose] public section
open Set Filter Function Complex Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A holomorphic map between positive finite round annuli has an actual
holomorphic strip lift and one integral deck-translation period. -/
theorem exists_strip_lift_round_annulus_map
    (f : ℂ → ℂ) (H K : ℝ) (hH : 0 < H) (hK : 0 < K)
    (hf : DifferentiableOn ℂ f {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1})
    (hm : MapsTo f {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1}
      {z | Real.exp (-(2*Real.pi)*K) < ‖z‖ ∧ ‖z‖ < 1}) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (translationStrip H) ∧
      MapsTo F (translationStrip H) (translationStrip K) ∧
      (∀ z ∈ translationStrip H, translationExp 1 (F z) = f (translationExp 1 z)) ∧
      ∃ j : ℤ, ∀ z ∈ translationStrip H, F (z+1) = F z + (j : ℂ) := by
  let S := openTranslationStrip H
  have hSo : IsOpen (translationStrip H) := S.isOpen
  have hSne : (translationStrip H).Nonempty := by
    refine ⟨⟨0,H/2⟩, ?_⟩
    change 0 < H/2 ∧ H/2 < H
    constructor <;> linarith
  have hSc : Convex ℝ (translationStrip H) :=
    (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt H)
  let : ContractibleSpace (translationStrip H) := hSc.contractibleSpace hSne
  have hSsc : IsSimplyConnected (translationStrip H) := SimplyConnectedSpace.ofContractible _
  let : PreconnectedSpace S := Subtype.preconnectedSpace hSc.isPreconnected
  have hEm : MapsTo (translationExp 1) (translationStrip H)
      {z | Real.exp (-(2*Real.pi)*H) < ‖z‖ ∧ ‖z‖ < 1} := by
    intro z hz
    have he := mem_image_of_mem (translationExp 1) hz
    rw [translationExp_image_strip 1 zero_lt_one H] at he
    simpa only [div_one] using he
  have hg : DifferentiableOn ℂ (fun z => f (translationExp 1 z)) (translationStrip H) :=
    hf.comp (differentiable_translationExp 1).differentiableOn hEm
  have hg0 : (0 : ℂ) ∉ (fun z => f (translationExp 1 z)) '' translationStrip H := by
    rintro ⟨z, hz, he⟩
    have hp := (hm (hEm hz)).1
    dsimp only at he
    rw [he, norm_zero] at hp
    exact (Real.exp_pos _).not_gt hp
  obtain ⟨L, hL, heL⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hSsc hSo hg hg0
  let c : ℂ := ((2*Real.pi : ℝ) : ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne') Complex.I_ne_zero
  let F : ℂ → ℂ := fun z => c⁻¹*L z
  have hF : DifferentiableOn ℂ F (translationStrip H) := (differentiableOn_const _).mul hL
  have hFE : ∀ z ∈ translationStrip H, translationExp 1 (F z) = f (translationExp 1 z) := by
    intro z hz
    change Complex.exp ((((2*Real.pi/1 : ℝ) : ℂ)*Complex.I)*(c⁻¹*L z)) = _
    simp only [div_one]
    change Complex.exp (c*(c⁻¹*L z)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact heL hz
  have hFm : MapsTo F (translationStrip H) (translationStrip K) := by
    intro z hz
    have hp : Real.exp (-(2*Real.pi)*K) < ‖f (translationExp 1 z)‖ ∧
        ‖f (translationExp 1 z)‖ < 1 := hm (hEm hz)
    rw [← hFE z hz, norm_translationExp] at hp
    simp only [div_one] at hp
    have hlo := Real.exp_lt_exp.mp hp.1
    have hhi := Real.exp_lt_one_iff.mp hp.2
    change 0 < (F z).im ∧ (F z).im < K
    constructor <;> nlinarith [Real.pi_pos]
  have hshift (z : ℂ) (hz : z ∈ translationStrip H) : z+1 ∈ translationStrip H := by
    change 0 < (z+1).im ∧ (z+1).im < H
    have hh : 0 < z.im ∧ z.im < H := hz
    simpa only [Complex.add_im, Complex.one_im, add_zero] using hh
  have hEper (z : ℂ) : translationExp 1 (z+1) = translationExp 1 z :=
    (translationExp_eq_iff 1 one_ne_zero _ _).mpr ⟨1, by simp⟩
  obtain ⟨z₀, hz₀⟩ := hSne
  have hbase : translationExp 1 (F (z₀+1)) = translationExp 1 (F z₀) := by
    rw [hFE _ (hshift z₀ hz₀), hFE _ hz₀, hEper]
  obtain ⟨j, hj⟩ := (translationExp_eq_iff 1 one_ne_zero _ _).mp hbase
  have hj₀ : F (z₀+1) = F z₀ + (j : ℂ) := by simpa only [zsmul_eq_mul, mul_one, Complex.ofReal_intCast] using hj
  let shift : S → S := fun z => ⟨(z : ℂ)+1, hshift z z.2⟩
  have hshc : Continuous shift := (continuous_subtype_val.add_const 1).subtype_mk _
  have hFc : Continuous (fun z : S => F z) := hF.continuousOn.domRestrict
  let A : S → ℂ := fun z => c*F (shift z)
  let B : S → ℂ := fun z => c*(F z+(j : ℂ))
  have hAc : Continuous A := continuous_const.mul (hFc.comp hshc)
  have hBc : Continuous B := continuous_const.mul (hFc.add_const _)
  have hAB : A = B := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hAc hBc ?_ ⟨z₀,hz₀⟩ ?_
    · funext z
      apply Subtype.ext
      change Complex.exp (A z) = Complex.exp (B z)
      have hJ : translationExp 1 (F z+(j : ℂ)) = translationExp 1 (F z) :=
        (translationExp_eq_iff 1 one_ne_zero _ _).mpr ⟨j, by simp⟩
      calc
        Complex.exp (A z) = translationExp 1 (F (shift z)) := by simp only [A, translationExp, div_one, c]
        _ = f (translationExp 1 ((z : ℂ)+1)) := hFE _ (shift z).2
        _ = f (translationExp 1 z) := by rw [hEper]
        _ = translationExp 1 (F z) := (hFE _ z.2).symm
        _ = translationExp 1 (F z+(j : ℂ)) := hJ.symm
        _ = Complex.exp (B z) := by simp only [B, translationExp, div_one, c]
    · change c*F (z₀+1) = c*(F z₀+(j : ℂ))
      rw [hj₀]
  refine ⟨F, hF, hFm, hFE, j, ?_⟩
  intro z hz
  exact mul_left_cancel₀ hc (congrFun hAB ⟨z,hz⟩)

end MCWDClassification



