module
public import MCWDClassification.AreaDiscGreenPotentialContinuity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
open Set Filter Topology Metric MeasureTheory Complex Function
open scoped ComplexConjugate Real
noncomputable section
namespace MCWDClassification

/-- An actual compact omitted set supplies a common local logarithm
neighborhood. Both normalized ratios equal1 at the centre, so the compact
tube lemma keeps them in the principal slit plane. All local analytic data
and the real Green-kernel identity are derived from the explicit formulas. -/
theorem disc_green_normalized_log_neighborhood
    {K : Set ℂ} (hK : IsCompact K) (hKdisc : K ⊆ ball 0 1)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (hz₀K : z₀ ∉ K) :
    let L : ℂ → ℂ → ℂ := fun z w =>
      Complex.log ((1-conj w*z)/(1-conj w*z₀))-Complex.log ((z-w)/(z₀-w))
    let D : ℂ → ℂ → ℂ := fun z w =>
      ((1-conj w*z)/(1-conj w*z₀))⁻¹*((-conj w)/(1-conj w*z₀))-
        ((z-w)/(z₀-w))⁻¹*((1 : ℂ)/(z₀-w))
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ ball 0 1 ∧
      ContinuousOn (fun p : ℂ × ℂ => L p.1 p.2) (U ×ˢ K) ∧
      ContinuousOn (fun p : ℂ × ℂ => D p.1 p.2) (U ×ˢ K) ∧
      (∀ z ∈ U, ∀ w ∈ K, HasDerivAt (fun x => L x w) (D z w) z) ∧
      ∀ z ∈ U, ∀ w ∈ K,
        (L z w).re = (Real.log ‖1-conj w*z‖-Real.log ‖z-w‖)-
          (Real.log ‖1-conj w*z₀‖-Real.log ‖z₀-w‖) := by
  dsimp only
  let R₁ : ℂ × ℂ → ℂ := fun p => (1-conj p.2*p.1)/(1-conj p.2*z₀)
  let R₂ : ℂ × ℂ → ℂ := fun p => (p.1-p.2)/(z₀-p.2)
  let W : Set (ℂ × ℂ) := {p | 1-conj p.2*z₀ ≠ 0 ∧ z₀-p.2 ≠ 0}
  have hd₀ : Continuous (fun p : ℂ × ℂ => 1-conj p.2*z₀) :=
    continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_const)
  have hn₀ : Continuous (fun p : ℂ × ℂ => z₀-p.2) := continuous_const.sub continuous_snd
  have hd : Continuous (fun p : ℂ × ℂ => 1-conj p.2*p.1) :=
    continuous_const.sub ((Complex.continuous_conj.comp continuous_snd).mul continuous_fst)
  have hn : Continuous (fun p : ℂ × ℂ => p.1-p.2) := continuous_fst.sub continuous_snd
  have hW : IsOpen W := (isOpen_compl_singleton.preimage hd₀).inter
    (isOpen_compl_singleton.preimage hn₀)
  have hR₁ : ContinuousOn R₁ W := hd.continuousOn.div hd₀.continuousOn (fun p hp => hp.1)
  have hR₂ : ContinuousOn R₂ W := hn.continuousOn.div hn₀.continuousOn (fun p hp => hp.2)
  let O : Set (ℂ × ℂ) := (W ∩ R₁ ⁻¹' Complex.slitPlane) ∩ R₂ ⁻¹' Complex.slitPlane
  have hO : IsOpen O := (hR₂.mono inter_subset_left).isOpen_inter_preimage
    (hR₁.isOpen_inter_preimage hW Complex.isOpen_slitPlane) Complex.isOpen_slitPlane
  have hOK : ({z₀} : Set ℂ) ×ˢ K ⊆ O := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have he : z = z₀ := hz
    subst z
    have hdne := FunctionTheory.blaschke_denominator_ne_zero
      (mem_ball_zero_iff.mp (hKdisc hw)) hz₀.le
    have hnne : z₀-w ≠ 0 := sub_ne_zero.mpr (fun he => hz₀K (he.symm ▸ hw))
    refine ⟨⟨⟨hdne,hnne⟩,?_⟩,?_⟩
    · simpa only [mem_preimage,R₁,Prod.fst,Prod.snd,div_self hdne] using Complex.one_mem_slitPlane
    · simpa only [mem_preimage,R₂,Prod.fst,Prod.snd,div_self hnne] using Complex.one_mem_slitPlane
  obtain ⟨U₀,V,hU₀,_hV,hzU₀,hKV,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK hO hOK
  let U := U₀ ∩ ball (0 : ℂ) 1
  have hU : IsOpen U := hU₀.inter isOpen_ball
  have hzU : z₀ ∈ U := ⟨hzU₀ (mem_singleton z₀),mem_ball_zero_iff.mpr hz₀⟩
  have hUKO : U ×ˢ K ⊆ O := (prod_mono inter_subset_left hKV).trans hprod
  have hUKW : U ×ˢ K ⊆ W := fun p hp => (hUKO hp).1.1
  have hR₁c : ContinuousOn R₁ (U ×ˢ K) := hR₁.mono hUKW
  have hR₂c : ContinuousOn R₂ (U ×ˢ K) := hR₂.mono hUKW
  have hslit₁ : ∀ p ∈ U ×ˢ K, R₁ p ∈ Complex.slitPlane := fun p hp => (hUKO hp).1.2
  have hslit₂ : ∀ p ∈ U ×ˢ K, R₂ p ∈ Complex.slitPlane := fun p hp => (hUKO hp).2
  have hcoef₁ : ContinuousOn (fun p : ℂ × ℂ => (-conj p.2)/(1-conj p.2*z₀)) (U ×ˢ K) :=
    (Complex.continuous_conj.comp continuous_snd).neg.continuousOn.div hd₀.continuousOn
      (fun p hp => (hUKW hp).1)
  have hcoef₂ : ContinuousOn (fun p : ℂ × ℂ => (1 : ℂ)/(z₀-p.2)) (U ×ˢ K) :=
    continuousOn_const.div hn₀.continuousOn (fun p hp => (hUKW hp).2)
  refine ⟨U,hU,hzU,inter_subset_right,
    (hR₁c.clog hslit₁).sub (hR₂c.clog hslit₂),
    ((hR₁c.inv₀ (fun p hp => Complex.slitPlane_ne_zero (hslit₁ p hp))).mul hcoef₁).sub
      ((hR₂c.inv₀ (fun p hp => Complex.slitPlane_ne_zero (hslit₂ p hp))).mul hcoef₂),?_,?_⟩
  · intro z hz w hw
    have hd₁ : HasDerivAt (fun x : ℂ => (1-conj w*x)/(1-conj w*z₀))
        ((-conj w)/(1-conj w*z₀)) z := by
      simpa only [mul_one,one_mul,Pi.sub_apply,id_eq,div_eq_mul_inv,smul_eq_mul,mul_comm] using
        (((hasDerivAt_id z).const_mul (conj w)).const_sub 1).div_const (1-conj w*z₀)
    have hd₂ : HasDerivAt (fun x : ℂ => (x-w)/(z₀-w)) ((1 : ℂ)/(z₀-w)) z :=
      ((hasDerivAt_id z).sub_const w).div_const (z₀-w)
    exact ((Complex.hasDerivAt_log (hslit₁ (z,w) ⟨hz,hw⟩)).comp z hd₁).sub
      ((Complex.hasDerivAt_log (hslit₂ (z,w) ⟨hz,hw⟩)).comp z hd₂)
  · intro z hz w hw
    have hfixed : (z,w) ∈ W := hUKW (show (z,w) ∈ U ×ˢ K from ⟨hz,hw⟩)
    have hdne := hfixed.1
    have hnne := hfixed.2
    have hdzne : 1-conj w*z ≠ 0 :=
      (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit₁ (z,w) ⟨hz,hw⟩))).1
    have hnzne : z-w ≠ 0 :=
      (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero (hslit₂ (z,w) ⟨hz,hw⟩))).1
    rw [Complex.sub_re,Complex.log_re,Complex.log_re,norm_div,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hdzne) (norm_ne_zero_iff.mpr hdne),
      Real.log_div (norm_ne_zero_iff.mpr hnzne) (norm_ne_zero_iff.mpr hnne)]
    ring

end MCWDClassification
