module
public import MCWDClassification.AnalyticInverseAxisRadial
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Literal parallel coordinates for a retained inverse-axis edge. -/
def inverseAxisOffsetCoord (d h t : ℝ) : ℂ := (h : ℂ)+((d*t : ℝ) : ℂ)*Complex.I

def inverseAxisBank (e : OpenPartialHomeomorph ℂ ℂ) (d h t : ℝ) : ℂ :=
  e.symm (inverseAxisOffsetCoord d h t)

@[simp] theorem inverseAxisOffsetCoord_re (d h t : ℝ) :
    (inverseAxisOffsetCoord d h t).re = h := by simp [inverseAxisOffsetCoord]
@[simp] theorem inverseAxisOffsetCoord_im (d h t : ℝ) :
    (inverseAxisOffsetCoord d h t).im = d*t := by simp [inverseAxisOffsetCoord]

@[simp] theorem inverseAxisOffsetCoord_dist_zero (d h t : ℝ) :
    dist (inverseAxisOffsetCoord d h t) (inverseAxisOffsetCoord d 0 t) = |h| := by
  simp [inverseAxisOffsetCoord,dist_eq_norm]

/-- Compactness derives a common genuine chart tube around the ORIGINAL
axis segment. This is not a supplied tubular-neighbourhood certificate. -/
theorem inverse_axis_compact_offset_tube
    (e : OpenPartialHomeomorph ℂ ℂ) (d a b : ℝ)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ η : ℝ,0 < η ∧ ∃ K : Set ℂ,IsCompact K ∧ K ⊆ e.target ∧
      ∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d h t ∈ K := by
  let A := (inverseAxisOffsetCoord d 0) '' Icc a b
  have hcont : Continuous (inverseAxisOffsetCoord d 0) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  have hA : IsCompact A := isCompact_Icc.image hcont
  have hAt : A ⊆ e.target := by rintro _ ⟨t,ht,rfl⟩;exact htarget t ht
  obtain ⟨η,hη,hηt⟩ := hA.exists_cthickening_subset_open e.open_target hAt
  refine ⟨η,hη,cthickening η A,hA.cthickening,hηt,?_⟩
  intro h hh t ht
  apply mem_cthickening_of_dist_le _ (inverseAxisOffsetCoord d 0 t) η A ⟨t,ht,rfl⟩
  simpa only [inverseAxisOffsetCoord_dist_zero] using hh

/-- Actual inverse-chart parallel banks are injective and geometrically
disjoint for different offsets, with their exact signed chart coordinates. -/
theorem inverse_axis_offset_bank_geometry
    (e : OpenPartialHomeomorph ℂ ℂ) {d a b η : ℝ} (hd : d ≠ 0)
    (htarget : ∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc a b,inverseAxisOffsetCoord d h t ∈ e.target) :
    (∀ h : ℝ,|h| ≤ η → ContinuousOn (inverseAxisBank e d h) (Icc a b) ∧
      InjOn (inverseAxisBank e d h) (Icc a b) ∧
      ∀ t ∈ Icc a b,inverseAxisBank e d h t ∈ e.source ∧
        e (inverseAxisBank e d h t) = inverseAxisOffsetCoord d h t) ∧
    ∀ h k : ℝ,|h| ≤ η → |k| ≤ η → h ≠ k →
      Disjoint ((inverseAxisBank e d h) '' Icc a b) ((inverseAxisBank e d k) '' Icc a b) := by
  have hc (h : ℝ) : Continuous (inverseAxisOffsetCoord d h) := by
    unfold inverseAxisOffsetCoord
    fun_prop
  constructor
  · intro h hh
    refine ⟨e.symm.continuousOn.comp (hc h).continuousOn (htarget h hh),?_,?_⟩
    · intro t ht u hu heq
      have hcoord := e.symm.injOn (htarget h hh t ht) (htarget h hh u hu) heq
      have him := congrArg Complex.im hcoord
      simpa only [inverseAxisOffsetCoord_im,mul_right_inj' hd] using him
    · intro t ht
      exact ⟨e.map_target (htarget h hh t ht),e.right_inv (htarget h hh t ht)⟩
  · intro h k hh hk hne
    apply disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ ⟨u,hu,heq⟩
    have hcoord := e.symm.injOn (htarget k hk u hu) (htarget h hh t ht) heq
    have hre := congrArg Complex.re hcoord
    exact hne (by simpa only [inverseAxisOffsetCoord_re] using hre.symm)

/-- Both displaced banks remain real analytic with NONZERO actual velocity,
derived from inverse-chart injectivity. The original zero bank is retained. -/
theorem inverse_axis_offset_bank_regular
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d h t : ℝ} (hd : d ≠ 0) (ht : inverseAxisOffsetCoord d h t ∈ e.target) :
    AnalyticAt ℝ (inverseAxisBank e d h) t ∧
      deriv (inverseAxisBank e d h) t =
        deriv e.symm (inverseAxisOffsetCoord d h t) * ((d : ℂ)*Complex.I) ∧
      deriv (inverseAxisBank e d h) t ≠ 0 := by
  have hl : AnalyticAt ℝ (inverseAxisOffsetCoord d h) t := by
    unfold inverseAxisOffsetCoord
    exact analyticAt_const.add (((Complex.ofRealCLM.analyticAt (d*t)).comp
      ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => d) t).mul analyticAt_id)).mul analyticAt_const)
  have ha : AnalyticAt ℝ (inverseAxisBank e d h) t :=
    ((hei _ ht).restrictScalars (𝕜 := ℝ)).comp hl
  have hline : HasDerivAt (fun z : ℂ => (h : ℂ)+(d : ℂ)*z*Complex.I)
      ((d : ℂ)*Complex.I) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).const_mul (d : ℂ)).mul_const Complex.I).const_add (h : ℂ)
  have hout : HasDerivAt e.symm (deriv e.symm (inverseAxisOffsetCoord d h t))
      ((h : ℂ)+(d : ℂ)*(t : ℂ)*Complex.I) := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_mul] using (hei _ ht).differentiableAt.hasDerivAt
  have heq : deriv (inverseAxisBank e d h) t =
      deriv e.symm (inverseAxisOffsetCoord d h t) * ((d : ℂ)*Complex.I) := by
    change deriv (fun s : ℝ => e.symm (inverseAxisOffsetCoord d h s)) t = _
    simpa only [inverseAxisOffsetCoord,Function.comp_def,Complex.ofReal_mul]
      using ((hout.comp (t : ℂ) hline).comp_ofReal).deriv
  refine ⟨ha,heq,heq ▸ mul_ne_zero ?_ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) Complex.I_ne_zero)⟩
  exact TauCeti.deriv_ne_zero_of_injOn hei.differentiableOn e.open_target e.symm.injOn ht
end MCWDClassification
