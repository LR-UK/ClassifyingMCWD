module
public import MCWDClassification.AhlforsMixedShortAreaTrace

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Bornology
open scoped ENNReal NNReal BigOperators
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The SAME chosen separated side has both controlled spherical area and
controlled ORIGINAL fixed affine-arc spherical speed integral, with no length
restriction. Constants depend only on the fixed target (hence are valid for
any fixed nonzero affine arc and parameter subset). Actual finite physical
loop/crosscut decomposition remains an explicit ordinary input. -/
theorem finite_jordan_polygon_mixed_area_trace_separator
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
      ∀ (I : Type) [Fintype I] (c : I → ActualRelativeCurve U) (L : I → ℝ),
      (∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) →
      (∀ i,0 ≤ L i) →
      (∀ i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((c i).trace t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal (L i)) →
      ∀ A B : Set ℂ,IsOpen A → IsOpen B → Disjoint A B → A ⊆ U → B ⊆ U →
      U \ (⋃ i,(c i).relativeCarrier) ⊆ A ∪ B →
      ∀ x v : ℂ,v ≠ 0 → ∀ J : Set ℝ,
      ((∫⁻ z in A,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*(∑ i,L i)) * NNReal.pi) ∧
        affineSphericalTrace x v J A ≤ ENNReal.ofReal (b*(∑ i,L i))) ∨
      ((∫⁻ z in B,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*(∑ i,L i)) * NNReal.pi) ∧
        affineSphericalTrace x v J B ≤ ENNReal.ofReal (b*(∑ i,L i))) := by
  classical
  obtain ⟨ε,hε,a,ha,b,hb,hshort⟩ := finite_jordan_polygon_short_mixed_area_trace_separator
    hU hcU hbU s hJ hdis hfront hpoly
  obtain ⟨M,hM,hbound⟩ := hbU.exists_pos_norm_le
  have hUball : U ⊆ closedBall (0:ℂ) M := by
    intro z hz
    simpa only [mem_closedBall,dist_zero_right] using hbound z hz
  have hvol : volume U ≤ ENNReal.ofReal (M^2) * NNReal.pi := by
    rw [ENNReal.ofReal_pow hM.le]
    exact (measure_mono hUball).trans_eq (Complex.volume_closedBall (0:ℂ) M)
  have hareaU : (∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * (ENNReal.ofReal (M^2) * NNReal.pi) :=
    (spherical_chart_area_le_four_volume U).trans (mul_le_mul' le_rfl hvol)
  let a' : ℝ := a+M^2/ε
  let b' : ℝ := b+(8*M)/ε
  have hratio : 0 ≤ M^2/ε := div_nonneg (sq_nonneg M) hε.le
  have htratio : 0 ≤ (8*M)/ε := by positivity
  have haa : a ≤ a' := le_add_of_nonneg_right hratio
  have hbb : b ≤ b' := le_add_of_nonneg_right htratio
  refine ⟨a',ha.trans_le haa,b',hb.trans_le hbb,?_⟩
  intro I inst c L hcd hL hvar A B hA hB hAB hAU hBU hcover x v hv J
  have htotal : 0 ≤ ∑ i,L i := Finset.sum_nonneg (fun i _ => hL i)
  have htraceU : affineSphericalTrace x v J U ≤ ENNReal.ofReal (8*M) := by
    simpa only [affineSphericalTrace] using
      ball_subset_affine_spherical_trace_bound hM.le hUball x v hv J
  by_cases ht : (∑ i,L i) < ε
  · have hLi : ∀ i,L i < ε := by
      intro i
      exact (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)).trans_lt ht
    have hsmall := hshort I c L hcd hL hLi hvar A B hA hB hAB hAU hBU hcover x v hv J
    have hareaGrow :
        4 * (ENNReal.ofReal (a*(∑ i,L i)) * NNReal.pi) ≤
        4 * (ENNReal.ofReal (a'*(∑ i,L i)) * NNReal.pi) :=
      mul_le_mul' le_rfl (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right haa htotal)) le_rfl)
    have htraceGrow : ENNReal.ofReal (b*(∑ i,L i)) ≤ ENNReal.ofReal (b'*(∑ i,L i)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbb htotal)
    rcases hsmall with hsmall | hsmall
    · exact Or.inl ⟨hsmall.1.trans hareaGrow,hsmall.2.trans htraceGrow⟩
    · exact Or.inr ⟨hsmall.1.trans hareaGrow,hsmall.2.trans htraceGrow⟩
  · have hεtotal : ε ≤ ∑ i,L i := le_of_not_gt ht
    have hMbound : M^2 ≤ a'*(∑ i,L i) := by
      calc
        M^2 = (M^2/ε)*ε := (div_mul_cancel₀ _ hε.ne').symm
        _ ≤ (M^2/ε)*(∑ i,L i) := mul_le_mul_of_nonneg_left hεtotal hratio
        _ ≤ a'*(∑ i,L i) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) htotal
    have hTbound : 8*M ≤ b'*(∑ i,L i) := by
      calc
        8*M = ((8*M)/ε)*ε := (div_mul_cancel₀ _ hε.ne').symm
        _ ≤ ((8*M)/ε)*(∑ i,L i) := mul_le_mul_of_nonneg_left hεtotal htratio
        _ ≤ b'*(∑ i,L i) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) htotal
    exact Or.inl ⟨(lintegral_mono_set hAU).trans
      (hareaU.trans (mul_le_mul' le_rfl (mul_le_mul'
        (ENNReal.ofReal_le_ofReal hMbound) le_rfl))),
      (affineSphericalTrace_mono x v J hAU).trans
        (htraceU.trans (ENNReal.ofReal_le_ofReal hTbound))⟩

end MCWDClassification
