module
public import MCWDClassification.MeromorphicNativeBoundaryMeanComparison
public import MCWDClassification.TargetUniformActualMultiplicityMean
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- FIXED-TARGET native boundary mean: a,b are chosen BEFORE every map,
source target network, radius and native piece. The actual cell equality
is explicit; inward count/trace limits and actual layer means are derived.
Only ordinary actual inner curves/core/relativeclosure/variation budgets
remain geometric application data, with no boundary-mean conclusion input. -/
theorem fixed_target_uniform_native_original_boundary_mean_comparison
    (U : TopologicalSpace.Opens ℂ) (hcU : IsConnected (U : Set ℂ)) (hUk : IsCompact (closure (U : Set ℂ)))
    (b₀ : Finset (Set ℂ)) (hJ : ∀ B ∈ b₀,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ b₀,∀ B' ∈ b₀,B ≠ B' → Disjoint B B')
    (hfrontU : frontier (U : Set ℂ) = ⋃ B ∈ b₀,B)
    (T : Finset (frontier (U : Set ℂ))) (K K' : NNReal)
    (e : frontier (U : Set ℂ) → ℂ ≃ₜ ℂ) (V : frontier (U : Set ℂ) → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier (U : Set ℂ) ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ (U : Set ℂ) ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier (U : Set ℂ),∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
    ∀ {ι : Type*} (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a₀ : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (_hA : IsClosed (⋃ j,A j)) (i₀ : ι)
    (_havoid : Disjoint (A i₀)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))),
    let U₀ := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U₀ ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a₀
    let K₀ := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
    (f.representative '' (K₀ ∩ frontier C)).Finite →
    ∀ x ∈ C \ K₀,
      let D := connectedComponentIn (C \ K₀) x
      connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x) = (U : Set ℂ) →
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
      ∀ B : ℕ → ℕ → Set ℂ,
      (∀ j < N,∀ n,IsOpen (B j n)) → (∀ j < N,∀ n,B j n ⊆ (U : Set ℂ)) →
      (∀ j < N,∀ n,closure (B j n) ∩ (U : Set ℂ) ⊆
        {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
      (∀ j < N,∀ Q : Set ℂ,IsCompact Q →
        Q ⊆ {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} →
        ∀ᶠ n in atTop,Q ⊆ B j n) →
      ∀ (I : ℕ → ℕ → Type) [∀ j n,Fintype (I j n)]
        (c : ∀ j n,I j n → MCWDClassification.ActualRelativeCurve (U : Set ℂ)) (L : ∀ j n,I j n → ℝ),
      (∀ j < N,∀ n i k,i ≠ k → Disjoint (c j n i).relativeCarrier (c j n k).relativeCarrier) →
      (∀ j < N,∀ n i,0 ≤ L j n i) →
      (∀ j < N,∀ n i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
        ((c j n i).trace t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j n i)) →
      (∀ j < N,∀ n,(U : Set ℂ) \ (⋃ i,(c j n i).relativeCarrier) ⊆ B j n ∪ ((U : Set ℂ) \ closure (B j n))) →
      ∀ ℓ : ℕ → ℝ,(∀ j < N,Tendsto (fun n => ∑ i,L j n i) atTop (𝓝 (ℓ j))) →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier (U : Set ℂ)) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ (U : Set ℂ)) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫⁻ z in D,ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2)).toReal /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∫⁻ s in Icc (-r) r,((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞)*
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal| ≤
        ((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * ∑ j ∈ Finset.range N,ℓ j := by
  classical
  obtain ⟨a,ha,b,hb,hAll⟩ := occupied_target_uniform_actual_multiplicity_mean_comparison
    U hcU hUk T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨a,ha,b,hb,?_⟩
  intro ι f hn z hz n Ω hΩ hΩk hΩV a₀ R A hA i₀ havoid
  dsimp only
  intro hE x hx hCell
  let C := connectedComponentIn (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a₀
  let K₀ := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K₀) x
  obtain ⟨DO,VO,hDO,hVO,_hDc,_hVc,hDk,hDreg,_hDU,hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a₀ R (⋃ j,A j) hA x hx
  have hD : IsOpen D := by simpa only [hDO,D] using DO.isOpen
  let D' : TopologicalSpace.Opens ℂ := ⟨D,hD⟩
  have hDk' : IsCompact (closure D) := by simpa only [hDO] using hDk
  have hDreg' : closure D ⊆ f.regularSet := by simpa only [hDO] using hDreg
  have hm' : MapsTo f.representative D' U := by
    change MapsTo f.representative D (U : Set ℂ)
    simpa only [hDO,hVO,hCell,D,K₀,C] using hm
  obtain ⟨N,hN,hOpen,hmean⟩ := hAll f hn D' hDk' hDreg' hm'
  refine ⟨N,hN,hOpen,?_⟩
  intro B hB hBU hcl hcore I inst c L hpair hL hvar hcut ℓ hlen ζ d ν hd r hr hbase hshift t ht htinside
  let J := Icc (-r) r
  let L₀ := MCWDClassification.affineSphericalTrace ζ d J univ
  let M₀ := ∫⁻ s in J,((closure D ∩ f.representative ⁻¹' {ζ+s • d}).encard : ℝ≥0∞)*
    ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ
  obtain ⟨hLpos,hLfin⟩ := MCWDClassification.affine_full_interval_trace_pos_finite ζ d hd hr
  have htraceEq (k : ℕ) : MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J (U : Set ℂ) =
      MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J univ := by
    unfold MCWDClassification.affineSphericalTrace
    rw [inter_eq_left.mpr (show J ⊆ {s : ℝ | ζ+t k • ν+s • d ∈ (U : Set ℂ)} from
      fun s hs => hshift (t k) (htinside k) s hs)]
    simp only [mem_univ,ofPred_true,inter_univ]
  have htracePos (k : ℕ) : 0 < (MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J (U : Set ℂ)).toReal := by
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
    A hA i₀ havoid hE x hx b₀ hJ hdis
    (by simpa only [hCell] using hfrontU) ζ d ν hd r hr
    (by simpa only [hCell] using hbase) (by simpa only [hCell] using hshift) t ht htinside
  have hnormfin : M₀/L₀ ≠ ∞ := ENNReal.div_ne_top hMfin hLpos.ne'
  have hlimR := (ENNReal.tendsto_toReal hnormfin).comp hlim
  simp only [Function.comp_def,hCell,ENNReal.toReal_div] at hlimR
  have hdenR : Tendsto (fun k => (MCWDClassification.affineSphericalTrace (ζ+t k • ν) d J (U : Set ℂ)).toReal)
      atTop (𝓝 L₀.toReal) := by
    simpa only [htraceEq] using (MCWDClassification.original_full_affine_test_trace_shift_tendsto ζ d ν hd hr t ht).2
  have hbound (k : ℕ) := hmean B hB hBU hcl hcore I c L hpair hL hvar hcut ℓ hlen
    (ζ+t k • ν) d hd J (htracePos k)
  exact MCWDClassification.original_boundary_mean_bound_of_inward_limits
    (ENNReal.toReal_pos hLpos.ne' hLfin).ne' _ _ hlimR hdenR hbound
end WanderingDynamics.PlaneMeromorphicMap
