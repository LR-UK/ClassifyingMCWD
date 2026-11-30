module
public import MCWDClassification.CompactRealCoordinateObstruction
public import MCWDClassification.JordanCurveAxisCharts
public import MCWDClassification.AnalyticArcRealCharts
public import MCWDClassification.ComplexSegmentEndpointHalfAxis
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
@[expose] public section
noncomputable section
open Set Function Filter Topology
namespace MCWDClassification

/-- Derive actual real charts on a Jordan carrier from the already proved
ambient Schoenflies axis coordinates, without an analytic regularity premise. -/
theorem jordan_carrier_subtype_real_charts {S : Set ℂ} (hS : TauCeti.IsJordanCurve S) :
    ∀ p : S,∃ e : OpenPartialHomeomorph S ℝ,p ∈ e.source := by
  intro p
  obtain ⟨e,hpe,_,haxis⟩ := exists_jordan_axis_coordinate hS p.property
  exact real_chart_on_subtype_of_axis_coordinate e S p hpe haxis

/-- A noncritical holomorphic map cannot send an entire actual Jordan
curve into an affine real line. The real target coordinate is continuous
and locally injective on the SAME Jordan carrier, so its attained maximum
contradicts the real-chart interval monotonicity theorem. -/
theorem not_isJordanCurve_of_noncritical_affine_real_map
    {f : ℂ → ℂ} {S : Set ℂ} {a b : ℂ} (hab : a ≠ b)
    (hf : ∀ p ∈ S,AnalyticAt ℂ f p) (hd : ∀ p ∈ S,deriv f p ≠ 0)
    (hline : ∀ p ∈ S,((f p-a)/(b-a)).im = 0) : ¬ TauCeti.IsJordanCurve S := by
  intro hS
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let : Nonempty S := hS.isConnected.nonempty.to_subtype
  let φ : S → ℝ := fun p => ((f p-a)/(b-a)).re
  have hfc : Continuous (fun p : S => f p) :=
    (show ContinuousOn f S from fun p hp => (hf p hp).continuousAt.continuousWithinAt).domRestrict
  have hc : Continuous φ := by
    dsimp [φ]
    exact Complex.continuous_re.comp ((hfc.sub continuous_const).div_const (b-a))
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hloc (p : S) : ∃ U : Set S,IsOpen U ∧ p ∈ U ∧ InjOn φ U := by
    obtain ⟨V,hV,hVi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero (hf p p.property)).mpr
      (hd p p.property)
    obtain ⟨O,hOV,hO,hpO⟩ := mem_nhds_iff.mp hV
    refine ⟨(Subtype.val : S → ℂ) ⁻¹' O,hO.preimage continuous_subtype_val,hpO,?_⟩
    intro x hx y hy hxy
    have hnorm : (f x-a)/(b-a) = (f y-a)/(b-a) := Complex.ext hxy
      ((hline x x.property).trans (hline y y.property).symm)
    have hff : f x = f y := sub_left_inj.mp ((div_left_inj' hba).mp hnorm)
    exact Subtype.ext (hVi (hOV hx) (hOV hy) hff)
  exact compact_real_chart_not_continuous_locally_injective_real
    (jordan_carrier_subtype_real_charts hS) φ hc hloc

/-- In particular, an actual Jordan curve cannot be contained in the
noncritical inverse image of a genuine target straight crosscut/segment. -/
theorem not_isJordanCurve_of_noncritical_map_to_segment
    {f : ℂ → ℂ} {S : Set ℂ} {a b : ℂ} (hab : a ≠ b)
    (hf : ∀ p ∈ S,AnalyticAt ℂ f p) (hd : ∀ p ∈ S,deriv f p ≠ 0)
    (himage : MapsTo f S (segment ℝ a b)) : ¬ TauCeti.IsJordanCurve S := by
  exact not_isJordanCurve_of_noncritical_affine_real_map hab hf hd
    (fun p hp => ((complex_segment_normalized_membership hab).mp (himage hp)).1)

end MCWDClassification
