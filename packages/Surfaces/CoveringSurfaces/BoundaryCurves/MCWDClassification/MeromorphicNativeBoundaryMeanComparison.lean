module
public import MCWDClassification.ActualMultiplicityLayerMeanComparison
public import MCWDClassification.MeromorphicNativeOriginalBoundaryTraceLimit
public import MCWDClassification.OriginalInwardTraceMeanLimits
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual canonical layer mean estimates pass to the ORIGINAL boundary
fibre trace using DERIVED inward branches and exact original trace limits.
Ordinary inner curves/core/relative-closure/budgets remain explicit; no
boundary-mean/lambda estimate, side placement or count identity is assumed.
The target atlas and finite Jordan boundary are ordinary SAME-cell geometry. -/
theorem forwardComponent_native_original_boundary_mean_comparison
    {ι : Type*} (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a₀ : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (hA : IsClosed (⋃ j,A j)) (i₀ : ι)
    (havoid : Disjoint (A i₀)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let U₀ := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U₀ ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a₀
    let K₀ := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
    (f.representative '' (K₀ ∩ frontier C)).Finite →
    ∀ x ∈ C \ K₀,
      let D := connectedComponentIn (C \ K₀) x
      let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
      ∀ (b₀ : Finset (Set ℂ)),(∀ B ∈ b₀,TauCeti.IsJordanCurve B) →
        (∀ B ∈ b₀,∀ B' ∈ b₀,B ≠ B' → Disjoint B B') → frontier Δ = ⋃ B ∈ b₀,B →
      ∀ (T : Finset (frontier Δ)) (K K' : NNReal)
        (e : frontier Δ → ℂ ≃ₜ ℂ) (V : frontier Δ → Set ℂ) (δ : ℝ),
      1 ≤ K → 1 ≤ K' → 0 < δ →
      (∀ j ∈ T,LipschitzWith K (e j) ∧ LipschitzWith K' (e j).symm ∧
        IsOpen (V j) ∧ (∀ w ∈ V j,w ∈ frontier Δ ↔ (e j w).im = 0) ∧
        (∀ w ∈ V j,w ∈ Δ ↔ 0 < (e j w).im)) →
      (∀ y ∈ frontier Δ,∃ j ∈ T,ball y δ ⊆ V j) →
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ Δ | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
      ∀ B : ℕ → ℕ → Set ℂ,
      (∀ j < N,∀ n,IsOpen (B j n)) → (∀ j < N,∀ n,B j n ⊆ Δ) →
      (∀ j < N,∀ n,closure (B j n) ∩ Δ ⊆
        {y ∈ Δ | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
      (∀ j < N,∀ Q : Set ℂ,IsCompact Q →
        Q ⊆ {y ∈ Δ | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} →
        ∀ᶠ n in atTop,Q ⊆ B j n) →
      ∀ (I : ℕ → ℕ → Type) [∀ j n,Fintype (I j n)]
        (c : ∀ j n,I j n → MCWDClassification.ActualRelativeCurve Δ) (L : ∀ j n,I j n → ℝ),
      (∀ j < N,∀ n i k,i ≠ k → Disjoint (c j n i).relativeCarrier (c j n k).relativeCarrier) →
      (∀ j < N,∀ n i,0 ≤ L j n i) →
      (∀ j < N,∀ n i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
        ((c j n i).trace t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j n i)) →
      (∀ j < N,∀ n,Δ \ (⋃ i,(c j n i).relativeCarrier) ⊆ B j n ∪ (Δ \ closure (B j n))) →
      ∀ ℓ : ℕ → ℝ,(∀ j < N,Tendsto (fun n => ∑ i,L j n i) atTop (𝓝 (ℓ j))) →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier Δ) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ Δ) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫⁻ z in D,ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2)).toReal /
          (∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∫⁻ s in Icc (-r) r,((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞)*
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal| ≤
        ((4*(a*Real.pi))/(∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * ∑ j ∈ Finset.range N,ℓ j := by
  classical
  dsimp only
  intro hE x hx
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a₀
  let K₀ := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K₀) x
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
  intro b₀ hJ hdis hfront T K K' e V δ hK1 hKi1 hδ hcharts hcover
  obtain ⟨DO,VO,hDO,hVO,_hDc,hVc,hDk,hDreg,_hDU,hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a₀ R (⋃ j,A j) hA x hx
  have hD : IsOpen D := by simpa only [hDO,D] using DO.isOpen
  have hΔ : IsOpen Δ := by simpa only [hVO,Δ] using VO.isOpen
  have hΔc : IsConnected Δ := by simpa only [hVO,Δ] using hVc
  have hΔk : IsCompact (closure Δ) := hΩk.of_isClosed_subset isClosed_closure
    (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
  let D' : TopologicalSpace.Opens ℂ := ⟨D,hD⟩
  let U' : TopologicalSpace.Opens ℂ := ⟨Δ,hΔ⟩
  have hDk' : IsCompact (closure D) := by simpa only [hDO] using hDk
  have hDreg' : closure D ⊆ f.regularSet := by simpa only [hDO] using hDreg
  have hm' : MapsTo f.representative D' U' := by
    change MapsTo f.representative D Δ
    simpa only [hDO,hVO,D,Δ,K₀,C] using hm
  obtain ⟨N,hN,hOpen,a,ha,b,hb,hmean⟩ := f.occupied_target_actual_multiplicity_layer_mean_comparison hn
    D' U' hDk' hDreg' hm' hΔc hΔk T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨N,hN,hOpen,a,ha,b,hb,?_⟩
  intro B hB hBU hcl hcore I inst c L hpair hL hvar hcut ℓ hlen ζ d ν hd r hr hbase hshift t ht htinside
  let J := Icc (-r) r
  let L₀ := MCWDClassification.affineSphericalTrace ζ d J univ
  let M₀ := ∫⁻ s in J,((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞)*
    ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  obtain ⟨hLpos,hLfin⟩ := MCWDClassification.affine_full_interval_trace_pos_finite ζ d hd hr
  have htraceEq (k : ℕ) : MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J Δ =
      MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J univ := by
    unfold MCWDClassification.affineSphericalTrace
    rw [inter_eq_left.mpr (show J ⊆ {s : ℝ | ζ+t k • ν+s • d ∈ Δ} from
      fun s hs => hshift (t k) (htinside k) s hs)]
    simp only [mem_univ,ofPred_true,inter_univ]
  have htracePos (k : ℕ) : 0 < (MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J Δ).toReal := by
    rw [htraceEq]
    obtain ⟨hp,hf⟩ := MCWDClassification.affine_full_interval_trace_pos_finite (ζ+t k • ν) d hd hr
    exact ENNReal.toReal_pos hp.ne' hf
  obtain ⟨Nc,hNc⟩ := f.exists_uniform_valence_compact_regular hn hDk' hDreg'
  have hcBound (y : ℂ) : ((closure D ∩ f.representative ⁻¹' {y}).encard : ℝ≥0∞) ≤ (Nc : ℝ≥0∞) := by
    exact_mod_cast (Set.encard_le_coe_iff_finite_ncard_le.mpr (hNc y))
  have hMfin : M₀ ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp : (Nc : ℝ≥0∞) ≠ ∞) hLfin)
    calc
      M₀ ≤ ∫⁻ s in J,(Nc : ℝ≥0∞)*
        ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ :=
          lintegral_mono (fun s => mul_le_mul' (hcBound (ζ+s • d)) le_rfl)
      _ = (Nc : ℝ≥0∞)*L₀ := by
        rw [lintegral_const_mul _ (MCWDClassification.measurable_affine_spherical_speed ζ d)]
        congr 1
        unfold L₀ MCWDClassification.affineSphericalTrace
        simp only [mem_univ,ofPred_true,inter_univ]
  have hlim := f.forwardComponent_native_original_boundary_trace_tendsto hn hz n hΩ hΩk hΩV a₀ R
    A hA i₀ havoid hE x hx b₀ hJ hdis hfront ζ d ν hd r hr hbase hshift t ht htinside
  have hnormfin : M₀/L₀ ≠ ∞ := ENNReal.div_ne_top hMfin hLpos.ne'
  have hlimR := (ENNReal.tendsto_toReal hnormfin).comp hlim
  simp only [Function.comp_def,ENNReal.toReal_div] at hlimR
  have hdenR : Tendsto (fun k => (MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J Δ).toReal)
      atTop (𝓝 L₀.toReal) := by
    simpa only [htraceEq] using (MCWDClassification.original_full_affine_test_trace_shift_tendsto ζ d ν hd hr t ht).2
  have hbound (k : ℕ) := hmean B hB hBU hcl hcore I c L hpair hL hvar hcut ℓ hlen
    (ζ+t k • ν) d hd J (htracePos k)
  exact MCWDClassification.original_boundary_mean_bound_of_inward_limits
    (ENNReal.toReal_pos hLpos.ne' hLfin).ne' _ _ hlimR hdenR hbound
end WanderingDynamics.PlaneMeromorphicMap
