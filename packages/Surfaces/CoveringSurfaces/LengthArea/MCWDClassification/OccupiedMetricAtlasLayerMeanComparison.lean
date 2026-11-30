module
public import MCWDClassification.OccupiedMetricAtlasLayerLimitSeparator
public import MCWDClassification.SphericalAreaTraceSelectedSideMean
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal BigOperators
namespace MCWDClassification
/-- Genuine one-layer normalized area/ORIGINAL affine-trace estimate,
derived from the actual separator, actual two-sided inner limits and exact
complement masses. Ordinary curve/region approximation data remain explicit;
no final layer inequality or global normalization-existence input. -/
theorem occupied_metric_atlas_inner_layer_normalized_mean_comparison
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (T : Finset (frontier U)) (K K' : NNReal)
    (e : frontier U → ℂ ≃ₜ ℂ) (V : frontier U → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier U ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ U ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier U,∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
      ∀ W : Set ℂ,IsOpen W → W ⊆ U →
      ∀ B : ℕ → Set ℂ,(∀ n,IsOpen (B n)) → (∀ n,B n ⊆ U) →
      (∀ n,closure (B n) ∩ U ⊆ W) →
      (∀ Q : Set ℂ,IsCompact Q → Q ⊆ W → ∀ᶠ n in atTop,Q ⊆ B n) →
      ∀ (I : ℕ → Type) [∀ n,Fintype (I n)]
        (c : ∀ n,I n → ActualRelativeCurve U) (L : ∀ n,I n → ℝ),
      (∀ n i j,i ≠ j → Disjoint (c n i).relativeCarrier (c n j).relativeCarrier) →
      (∀ n i,0 ≤ L n i) →
      (∀ n i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed ((c n i).trace t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal (L n i)) →
      (∀ n,U \ (⋃ i,(c n i).relativeCarrier) ⊆ B n ∪ (U \ closure (B n))) →
      ∀ ℓ : ℝ,Tendsto (fun n => ∑ i,L n i) atTop (𝓝 ℓ) →
      ∀ x v : ℂ,v ≠ 0 → ∀ J : Set ℝ,
      0 < (affineSphericalTrace x v J U).toReal →
      |(∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal /
          (∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal -
        (affineSphericalTrace x v J W).toReal / (affineSphericalTrace x v J U).toReal| ≤
        ((4*(a*Real.pi))/(∫⁻ z in U,ENNReal.ofReal (4/(1+‖z‖^2)^2)).toReal +
          b/(affineSphericalTrace x v J U).toReal)*ℓ := by
  obtain ⟨a,ha,b,hb,hbound⟩ := occupied_metric_atlas_inner_layer_area_trace_separator
    hU hcU hbU T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨a,ha,b,hb,?_⟩
  intro W hW hWU B hB hBU hcl hcore I inst c L hpair hL hvar hcut ℓ hlen x v hv J htrace
  have hℓ : 0 ≤ ℓ := le_of_tendsto_of_tendsto tendsto_const_nhds hlen
    (Eventually.of_forall fun n => Finset.sum_nonneg (fun i _ => hL n i))
  exact spherical_area_original_trace_normalized_side_bound hU hcU hbU hW.measurableSet hWU
    ha.le hb.le hℓ x v hv J htrace
    (hbound W hW hWU B hB hBU hcl hcore I c L hpair hL hvar hcut ℓ hlen x v hv J)

end MCWDClassification
