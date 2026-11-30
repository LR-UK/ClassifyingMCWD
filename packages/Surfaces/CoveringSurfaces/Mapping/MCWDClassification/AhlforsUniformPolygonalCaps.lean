module
public import MCWDClassification.AhlforsPolygonalFiniteMetricAtlas
public import MCWDClassification.AhlforsChartCrosscutLocation

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Actual mapped-path variation scales by the proved chart Lipschitz bound. -/
theorem mapped_path_variation_le_of_lipschitz {e : ℂ ≃ₜ ℂ} {K : NNReal}
    (hK : LipschitzWith K e) {p q : ℂ} {γ : Path p q} {L : ℝ}
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L) :
    eVariationOn (γ.map e.continuous) univ ≤ ENNReal.ofReal ((K:ℝ)*L) := by
  change eVariationOn (e ∘ γ) univ ≤ _
  calc
    eVariationOn (e ∘ γ) univ ≤ (K:ℝ≥0∞)*eVariationOn γ univ :=
      hK.lipschitzOnWith.comp_eVariationOn_le (t := univ) (fun _ _ => mem_univ _)
    _ ≤ (K:ℝ≥0∞)*ENNReal.ofReal L := mul_le_mul' le_rfl hvar
    _ = ENNReal.ofReal ((K:ℝ)*L) := by rw [ENNReal.ofReal_mul K.coe_nonneg]; simp

/-- A short actual crosscut in a selected occupied chart has an actual
Jordan cap in U and a uniform spherical AREA bound in its source variation. -/
theorem short_crosscut_cap_in_metric_window {U V : Set ℂ} {e : ℂ ≃ₜ ℂ}
    {K K' : NNReal} {δ L : ℝ} {p q : ℂ} {γ : Path p q}
    (hK : LipschitzWith K e) (hKi : LipschitzWith K' e.symm)
    (haxis : ∀ z ∈ V,z ∈ frontier U ↔ (e z).im = 0)
    (hside : ∀ z ∈ V,z ∈ U ↔ 0 < (e z).im)
    (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    (hγ : Function.Injective γ)
    (hγU : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U)
    (hL : 0 ≤ L) (hL1 : L ≤ 1) (hLδ : L < δ)
    (hvar : eVariationOn γ univ ≤ ENNReal.ofReal L)
    (hball : ball p δ ⊆ V) (hsmall : (K':ℝ)*((K:ℝ)*L) < δ) :
    TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
    ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
    (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
      ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
      4 * (ENNReal.ofReal (((K':ℝ)*(K:ℝ))^2*L) * NNReal.pi) := by
  have hrange := path_range_subset_of_variation_ball hL hLδ hvar hball
  have hpV : p ∈ V := hrange ⟨0,γ.source⟩
  have hqV : q ∈ V := hrange ⟨1,γ.target⟩
  have hupper : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → 0 < (e (γ t)).im :=
    fun t ht0 ht1 => (hside _ (hrange ⟨t,rfl⟩)).mp (hγU t ht0 ht1)
  have hout := chartCrosscut_local_domain_cap hKi (mul_nonneg K.coe_nonneg hL)
    (show (K:ℝ)*L ≤ (K:ℝ) from by nlinarith [K.coe_nonneg])
    (mapped_path_variation_le_of_lipschitz hK hvar)
    ((haxis p hpV).mp hp) ((haxis q hqV).mp hq) hγ hupper hsmall hball hside
  obtain ⟨hJordan,hinside,harea⟩ := hout
  refine ⟨hJordan,hinside,?_⟩
  have heq : (K':ℝ)^2*(K:ℝ)*((K:ℝ)*L) = ((K':ℝ)*(K:ℝ))^2*L := by ring
  rwa [heq] at harea

/-- The finite actual atlas supplies constants BEFORE the crosscut is
chosen. Every sufficiently short actual crosscut has a Jordan cap in its
original domain with a uniform spherical-area bound. Length here is actual
Euclidean path variation; spherical-length input is handled separately. -/
theorem finite_jordan_polygon_uniform_euclidean_caps
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ A : ℝ,0 < A ∧
      ∀ (p q : ℂ),p ∈ frontier U → q ∈ frontier U →
      ∀ γ : Path p q,Function.Injective γ →
      (∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) →
      ∀ L : ℝ,0 ≤ L → L < ε → eVariationOn γ univ ≤ ENNReal.ofReal L →
      ∃ e : ℂ ≃ₜ ℂ,TauCeti.IsJordanCurve (chartCrosscutBoundary e γ) ∧
        ComplexApproximation.fill (chartCrosscutBoundary e γ) \ chartCrosscutBoundary e γ ⊆ U ∧
        (∫⁻ z in ComplexApproximation.fill (chartCrosscutBoundary e γ),
          ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (A*L) * NNReal.pi) := by
  obtain ⟨T,K,K',e,V,δ,hK1,hKi1,hδ,hcharts,hcover⟩ :=
    finite_jordan_polygon_exists_uniform_metric_atlas hU hUc s hJ hdis hfront hpoly
  have hKreal : 1 ≤ (K:ℝ) := by exact_mod_cast hK1
  have hKireal : 1 ≤ (K':ℝ) := by exact_mod_cast hKi1
  have hprod : 0 < 2*(K:ℝ)*(K':ℝ) := by positivity
  have hAB : 1 ≤ (K':ℝ)*(K:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hKreal) (sub_nonneg.mpr hKireal)]
  refine ⟨min 1 (δ/(2*(K:ℝ)*(K':ℝ))),by positivity,
    ((K':ℝ)*(K:ℝ))^2,by positivity,?_⟩
  intro p q hp hq γ hγ hγU L hL hshort hvar
  have hL1 : L ≤ 1 := (lt_of_lt_of_le hshort (min_le_left _ _)).le
  have hLdiv : L < δ/(2*(K:ℝ)*(K':ℝ)) :=
    lt_of_lt_of_le hshort (min_le_right _ _)
  have htwice : (2*(K:ℝ)*(K':ℝ))*L < δ := by
    have hh := (lt_div_iff₀ hprod).mp hLdiv
    nlinarith
  have hsmall : (K':ℝ)*((K:ℝ)*L) < δ := by
    nlinarith [mul_nonneg (show 0 ≤ (K':ℝ)*(K:ℝ) by positivity) hL]
  have hLδ : L < δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAB) hL]
  obtain ⟨i,hi,hball⟩ := hcover p hp
  obtain ⟨hKe,hKie,_,haxis,hside⟩ := hcharts i hi
  exact ⟨e i,short_crosscut_cap_in_metric_window hKe hKie haxis hside hp hq hγ hγU
    hL hL1 hLδ hvar hball hsmall⟩

end MCWDClassification
