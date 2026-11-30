module
public import MCWDClassification.OccupiedMetricAtlasMixedSeparator
public import MCWDClassification.InnerApproximationSphericalSides
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal BigOperators
namespace MCWDClassification
/-- A single simultaneous selected-side bound survives the limit even if
its chosen side changes with n. No subsequence/side-choice premise. -/
theorem joint_two_side_bound_of_limits
    {a b c d u v : ℕ → ℝ≥0∞} {a₀ b₀ c₀ d₀ u₀ v₀ : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hbound : ∀ᶠ n in atTop,(a n ≤ u n ∧ b n ≤ v n) ∨ (c n ≤ u n ∧ d n ≤ v n)) :
    (a₀ ≤ u₀ ∧ b₀ ≤ v₀) ∨ (c₀ ≤ u₀ ∧ d₀ ≤ v₀) := by
  have hh := hbound.frequently
  rw [Filter.frequently_or_distrib] at hh
  rcases hh with hh | hh
  · exact Or.inl ⟨le_of_tendsto_of_tendsto_of_frequently ha hu (hh.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto_of_frequently hb hv (hh.mono fun _ h => h.2)⟩
  · exact Or.inr ⟨le_of_tendsto_of_tendsto_of_frequently hc hu (hh.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto_of_frequently hd hv (hh.mono fun _ h => h.2)⟩

/-- Apply the ACTUAL separator then the actual two-sided area/ORIGINAL
trace limit theorem. Explicit inputs are ordinary finite disjoint original
relative curves and inner-region relative-closure/compact-core data. No
layer/mean inequality, slit trace-nullness, total-length identity or global
normalization-existence premise is substituted for this derivation. -/
theorem occupied_metric_atlas_inner_layer_area_trace_separator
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
      ((∫⁻ z in W,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*ℓ) * NNReal.pi) ∧
        affineSphericalTrace x v J W ≤ ENNReal.ofReal (b*ℓ)) ∨
      ((∫⁻ z in U \ W,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*ℓ) * NNReal.pi) ∧
        affineSphericalTrace x v J (U \ W) ≤ ENNReal.ofReal (b*ℓ)) := by
  obtain ⟨a,ha,b,hb,hsep⟩ := occupied_metric_atlas_mixed_area_trace_separator
    hU hcU hbU T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨a,ha,b,hb,?_⟩
  intro W hW hWU B hB hBU hcl hcore I inst c L hpair hL hvar hcut ℓ hlen x v hv J
  obtain ⟨harea,hcomp,htrace⟩ := inner_approximation_spherical_area_and_original_trace_limits
    hU hbU hW hWU hB hBU hcl hcore
  obtain ⟨htrace,htraceComp⟩ := htrace x v hv J
  have hboundArea : Tendsto (fun n => 4*(ENNReal.ofReal (a*(∑ i,L n i))*NNReal.pi)) atTop
      (𝓝 (4*(ENNReal.ofReal (a*ℓ)*NNReal.pi))) := by
    have hbase := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hlen : Tendsto (fun n => a*(∑ i,L n i)) atTop (𝓝 (a*ℓ)))
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hbase
      (Or.inr (by simp))) (Or.inr (by norm_num))
  have hboundTrace : Tendsto (fun n => ENNReal.ofReal (b*(∑ i,L n i))) atTop
      (𝓝 (ENNReal.ofReal (b*ℓ))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hlen : Tendsto (fun n => b*(∑ i,L n i)) atTop (𝓝 (b*ℓ)))
  apply joint_two_side_bound_of_limits harea htrace hcomp htraceComp hboundArea hboundTrace
  apply Eventually.of_forall
  intro n
  exact hsep (I n) (c n) (L n) (hpair n) (hL n) (hvar n)
    (B n) (U \ closure (B n)) (hB n) (hU.sdiff isClosed_closure)
    (disjoint_left.mpr fun z hz hzc => hzc.2 (subset_closure hz))
    (hBU n) sdiff_subset (hcut n) x v hv J
end MCWDClassification
