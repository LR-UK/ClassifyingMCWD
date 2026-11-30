module
public import MCWDClassification.AhlforsMixedCapBalls
public import MCWDClassification.AhlforsAffineTraceUnion
public import MCWDClassification.AhlforsFiniteCapAssignment

@[expose] public section
noncomputable section
open Set MeasureTheory Bornology
open scoped ENNReal NNReal BigOperators
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The SAME separated side has controlled spherical area and controlled
ORIGINAL fixed affine-arc spherical trace. Both bounds are derived through
the SAME actual cap union; no final trace or side assignment is assumed. -/
theorem finite_jordan_polygon_short_mixed_area_trace_separator
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
      ∀ (I : Type) [Fintype I] (c : I → ActualRelativeCurve U) (L : I → ℝ),
      (∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) →
      (∀ i,0 ≤ L i) → (∀ i,L i < ε) →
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
  obtain ⟨ε,hε,hε1,k,hk,hcaps⟩ := finite_jordan_polygon_uniform_mixed_cap_balls
    hU hcU hbU s hJ hdis hfront hpoly
  refine ⟨ε,hε,k^2,sq_pos_of_pos hk,8*k,by positivity,?_⟩
  intro I inst c L hcd hL hshort hvar A B hA hB hAB hAU hBU hcover x v hv J
  choose C hactual hJordan harc hinside p hball using
    (fun i => hcaps (c i) (L i) (hL i) (hshort i) (hvar i))
  have harea (i : I) :
      (∫⁻ z in ComplexApproximation.fill (C i),ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
        4 * (ENNReal.ofReal (k^2*L i) * NNReal.pi) := by
    have hLi1 : L i ≤ 1 := (hshort i).le.trans hε1
    have hsq : ENNReal.ofReal (k*L i)^2 ≤ ENNReal.ofReal (k^2*L i) := by
      rw [← ENNReal.ofReal_pow (mul_nonneg hk.le (hL i))]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLi1 (hL i)) (sq_nonneg k)
      nlinarith
    exact (spherical_chart_area_le_four_volume _).trans
      (mul_le_mul' le_rfl (((measure_mono (hball i)).trans_eq
        (Complex.volume_closedBall (p i) (k*L i))).trans (mul_le_mul' hsq le_rfl)))
  have htrace (i : I) : affineSphericalTrace x v J (ComplexApproximation.fill (C i)) ≤
      ENNReal.ofReal ((8*k)*L i) := by
    simpa only [affineSphericalTrace,mul_assoc] using ball_subset_affine_spherical_trace_bound
      (mul_nonneg hk.le (hL i)) (hball i) x v hv J
  let t := Finset.univ.image C
  have hmem : ∀ i,C i ∈ t := fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have htJ : ∀ D ∈ t,TauCeti.IsJordanCurve D := by
    intro D hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    exact hJordan i
  have htUC : ∀ D ∈ t,IsConnected (U ∩ D) := by
    intro D hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    rw [harc i]
    exact (c i).relativeCarrier_isConnected
  have htcap : ∀ D ∈ t,ComplexApproximation.fill D \ D ⊆ U := by
    intro D hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    exact hinside i
  have htdis : ∀ D ∈ t,∀ E ∈ t,D ≠ E → Disjoint (U ∩ D) (U ∩ E) := by
    intro D hD E hE hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hE
    rw [harc i,harc j]
    exact hcd i j (fun hij => hne (hij ▸ rfl))
  have htcover : U \ ⋃ D ∈ t,D ⊆ A ∪ B := by
    intro x hx
    apply hcover
    refine ⟨hx.1,?_⟩
    intro hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    have hxC : x ∈ C i := ((harc i).symm ▸ hi : x ∈ U ∩ C i).2
    exact hx.2 (mem_iUnion.mpr ⟨C i,mem_iUnion.mpr ⟨hmem i,hxC⟩⟩)
  have hunion : (⋃ D ∈ t,ComplexApproximation.fill D) = ⋃ i,ComplexApproximation.fill (C i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨D,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hD,hxD⟩ := mem_iUnion.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
      exact mem_iUnion.mpr ⟨i,hxD⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨C i,mem_iUnion.mpr ⟨hmem i,hi⟩⟩
  have hassignment := finite_relative_caps_region_assignment t hU hcU htJ htUC htcap htdis
    hA hB hAB hAU hBU htcover
  rw [hunion] at hassignment
  have hsum : (∑ i,4 * (ENNReal.ofReal (k^2*L i) * NNReal.pi)) =
      4 * (ENNReal.ofReal (k^2*(∑ i,L i)) * NNReal.pi) := by
    rw [← Finset.mul_sum,← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg k) (hL i)),← Finset.mul_sum]
  have htotal : (∫⁻ z in ⋃ i,ComplexApproximation.fill (C i),ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * (ENNReal.ofReal (k^2*(∑ i,L i)) * NNReal.pi) := by
    calc
      _ ≤ ∑ i,∫⁻ z in ComplexApproximation.fill (C i),ENNReal.ofReal (4/(1+‖z‖^2)^2) := by
        simpa only [tsum_fintype] using
          (lintegral_iUnion_le (fun i => ComplexApproximation.fill (C i))
            (fun z => ENNReal.ofReal (4/(1+‖z‖^2)^2)))
      _ ≤ ∑ i,4 * (ENNReal.ofReal (k^2*L i) * NNReal.pi) := Finset.sum_le_sum (fun i _ => harea i)
      _ = _ := hsum
  have htraceTotal : affineSphericalTrace x v J (⋃ i,ComplexApproximation.fill (C i)) ≤
      ENNReal.ofReal ((8*k)*(∑ i,L i)) := by
    calc
      _ ≤ ∑ i,affineSphericalTrace x v J (ComplexApproximation.fill (C i)) :=
        affineSphericalTrace_iUnion_le x v J _
      _ ≤ ∑ i,ENNReal.ofReal ((8*k)*L i) := Finset.sum_le_sum (fun i _ => htrace i)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (by positivity : 0 ≤ 8*k) (hL i)),← Finset.mul_sum]
  rcases hassignment with hAcap | hBcap
  · exact Or.inl ⟨(lintegral_mono_set hAcap).trans htotal,
      (affineSphericalTrace_mono x v J hAcap).trans htraceTotal⟩
  · exact Or.inr ⟨(lintegral_mono_set hBcap).trans htotal,
      (affineSphericalTrace_mono x v J hBcap).trans htraceTotal⟩

end MCWDClassification
