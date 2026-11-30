module
public import MCWDClassification.TransverseTwoFunctionChart
public import MCWDClassification.AnalyticBankRadialTransversality
public import Mathlib.Topology.Algebra.Group.Basic
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Construct the two ACTUAL coordinates at a displaced bank/circle
crossing: signed bank coordinate and squared radial coordinate. The
nonzero triangular derivative follows from the original bank velocity,
not from an assumed transverse chart or corner normal form. -/
theorem exists_actual_bank_circle_pair_coordinate
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d k t ρ : ℝ} (hd : d ≠ 0) (c : ℂ)
    (ht : inverseAxisOffsetCoord d k t ∈ e.target)
    (hs : inverseAxisBank e d k t ∈ sphere c ρ)
    (hder : deriv (fun u => ‖inverseAxisBank e d k u-c‖^2) t ≠ 0) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ,
      inverseAxisBank e d k t ∈ q.source ∧ q.source ⊆ e.source ∧
      q (inverseAxisBank e d k t) = 0 ∧
      ∀ z ∈ q.source,(q z).re = (e z).re-k ∧ (q z).im = ‖z-c‖^2-ρ^2 := by
  let w0 := inverseAxisOffsetCoord d k t
  let g : ℂ → ℝ := fun w => ‖e.symm w-c‖^2-ρ^2
  have heStrict : HasStrictFDerivAt e.symm (fderiv ℝ e.symm w0) w0 :=
    ((hei w0 ht).restrictScalars (𝕜 := ℝ)).hasStrictFDerivAt
  let g' : ℂ →L[ℝ] ℝ := (2 • innerSL ℝ (e.symm w0-c)).comp (fderiv ℝ e.symm w0)
  have hg : HasStrictFDerivAt g g' w0 :=
    ((hasStrictFDerivAt_norm_sq (e.symm w0-c)).comp w0 (heStrict.sub_const c)).sub_const (ρ^2)
  have hlineC : HasDerivAt (fun z : ℂ => (k : ℂ)+(d : ℂ)*z*Complex.I)
      ((d : ℂ)*Complex.I) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).const_mul (d : ℂ)).mul_const Complex.I).const_add (k : ℂ)
  have hline : HasDerivAt (inverseAxisOffsetCoord d k) ((d : ℂ)*Complex.I) t := by
    change HasDerivAt (fun s : ℝ => (k : ℂ)+((d*s : ℝ) : ℂ)*Complex.I) _ t
    simpa only [Complex.ofReal_mul] using hlineC.comp_ofReal
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hline
  have hrad := inverse_axis_bank_radial_deriv e hei hd c ht
  have heq : g' ((d : ℂ)*Complex.I) = inverseAxisRadialVelocity e d c w0 :=
    hcomp.unique (hrad.sub_const (ρ^2))
  have htrans : g' Complex.I ≠ 0 := by
    intro hz
    apply hder
    rw [hrad.deriv,← heq,← Complex.real_smul,map_smul,hz,smul_zero]
  obtain ⟨v,hv0,hvf⟩ := exists_transverse_two_function_chart g w0 g' hg htrans
  let q := (e.trans v).trans (Homeomorph.addRight (-(k : ℂ))).toOpenPartialHomeomorph
  have hp : inverseAxisBank e d k t ∈ e.source := e.map_target ht
  have hept : e (inverseAxisBank e d k t) = w0 := e.right_inv ht
  have hqf (z : ℂ) : q z = (⟨(e z).re,g (e z)⟩ : ℂ) + -(k : ℂ) := by
    change v (e z) + -(k : ℂ) = _
    rw [congrFun hvf (e z)]
  refine ⟨q,⟨⟨hp,by change e (inverseAxisBank e d k t) ∈ v.source; rw [hept];exact hv0⟩,mem_univ _⟩,fun _ hz => hz.1.1,?_,?_⟩
  · rw [hqf]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,hept,w0,inverseAxisOffsetCoord_re,
        Complex.zero_re,add_neg_cancel]
    · have hn : ‖inverseAxisBank e d k t-c‖ = ρ := by simpa only [mem_sphere,dist_eq_norm] using hs
      change g (e (inverseAxisBank e d k t)) + -(k : ℂ).im = 0
      simp only [g,e.left_inv hp,hn,sub_self,Complex.ofReal_im,neg_zero,add_zero]
  · intro z hz
    rw [hqf]
    constructor
    · simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,sub_eq_add_neg]
    · change g (e z) + -(k : ℂ).im = _
      simp only [g,e.left_inv hz.1.1,Complex.ofReal_im,neg_zero,add_zero]
end MCWDClassification
