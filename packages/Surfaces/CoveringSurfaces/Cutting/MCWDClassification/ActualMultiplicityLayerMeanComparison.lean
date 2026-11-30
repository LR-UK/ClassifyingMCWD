module
public import MCWDClassification.MeromorphicPieceOpenAreaTraceLayers
public import MCWDClassification.OccupiedMetricAtlasLayerMeanComparison
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Bornology
open scoped Topology ENNReal NNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual bounded analytic multiplicity is decomposed into its DERIVED
open canonical layers and summed through the actual occupied-target
separator/limit proof. Finite curves, relative closure, compact cores and
variation budgets are ordinary explicit application data. No open-layer,
count identity, layer/mean estimate or total boundary-length identity is
assumed. The SAME source/target and ORIGINAL affine trace are retained. -/
theorem occupied_target_actual_multiplicity_layer_mean_comparison
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (D U : TopologicalSpace.Opens ℂ) (hDk : IsCompact (closure (D : Set ℂ)))
    (hDreg : closure (D : Set ℂ) ⊆ f.regularSet) (hm : MapsTo f.representative D U)
    (hcU : IsConnected (U : Set ℂ)) (hUk : IsCompact (closure (U : Set ℂ)))
    (T : Finset (frontier (U : Set ℂ))) (K K' : NNReal)
    (e : frontier (U : Set ℂ) → ℂ ≃ₜ ℂ) (V : frontier (U : Set ℂ) → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier (U : Set ℂ) ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ (U : Set ℂ) ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier (U : Set ℂ),∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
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
      ∀ ζ d : ℂ,d ≠ 0 → ∀ J : Set ℝ,
      0 < (MCWDClassification.affineSphericalTrace ζ d J U).toReal →
      |(∫⁻ z in (D : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2)).toReal /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∫⁻ s in J,(MCWDClassification.fibreMultiplicity f.representative D (ζ+s • d) : ℝ≥0∞)*
          ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ).toReal /
          (MCWDClassification.affineSphericalTrace ζ d J U).toReal| ≤
        ((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d J U).toReal) * ∑ j ∈ Finset.range N,ℓ j := by
  classical
  obtain ⟨N,hN,hOpen,hArea,hTrace⟩ := f.compact_regular_piece_open_area_and_original_trace_layers hn D U hDk hDreg hm
  obtain ⟨a,ha,b,hb,hcompare⟩ := MCWDClassification.occupied_metric_atlas_inner_layer_normalized_mean_comparison
    U.isOpen hcU (hUk.isBounded.subset subset_closure) T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨N,hN,hOpen,a,ha,b,hb,?_⟩
  intro B hB hBU hcl hcore I inst c L hpair hL hvar hcut ℓ hlen ζ d hd J htest
  let E := fun j : ℕ => {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}
  have hEU (j : ℕ) : E j ⊆ (U : Set ℂ) := fun _ hy => hy.1
  have hAreaUfin : (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)) ≠ ∞ :=
    (MCWDClassification.bounded_open_spherical_area_pos_finite U.isOpen hcU.nonempty hUk).2.ne
  have hAreaEfin (j : ℕ) : (∫⁻ y in E j,ENNReal.ofReal (4/(1+‖y‖^2)^2)) ≠ ∞ :=
    ne_top_of_le_ne_top hAreaUfin (lintegral_mono_set (hEU j))
  obtain ⟨M,hM,hMb⟩ := (hUk.isBounded.subset subset_closure).exists_pos_norm_le
  have hball : (U : Set ℂ) ⊆ closedBall (0 : ℂ) M := by
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using hMb w hw
  have hTraceUfin : MCWDClassification.affineSphericalTrace ζ d J U ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (MCWDClassification.ball_subset_affine_spherical_trace_bound hM.le hball ζ d hd J)
  have hTraceEfin (j : ℕ) : MCWDClassification.affineSphericalTrace ζ d J (E j) ≠ ∞ :=
    ne_top_of_le_ne_top hTraceUfin (MCWDClassification.affineSphericalTrace_mono ζ d J (hEU j))
  have hRealArea : (∫⁻ z in (D : Set ℂ),ENNReal.ofReal ((NoWanderingDomains.sphericalDeriv
      (FunctionTheory.meromorphicSphereValue f.representative) z)^2)).toReal =
      ∑ j ∈ Finset.range N,(∫⁻ y in E j,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal := by
    rw [hArea,ENNReal.toReal_sum (fun j _ => hAreaEfin j)]
  have hRealTrace : (∫⁻ s in J,(MCWDClassification.fibreMultiplicity f.representative D (ζ+s • d) : ℝ≥0∞)*
      ‖deriv (fun u : ℝ => NoWanderingDomains.stereoEmbed ((ζ+u • d : ℂ) : OnePoint ℂ)) s‖ₑ).toReal =
      ∑ j ∈ Finset.range N,(MCWDClassification.affineSphericalTrace ζ d J (E j)).toReal := by
    rw [hTrace,ENNReal.toReal_sum (fun j _ => hTraceEfin j)]
  have hlayer (j : ℕ) (hj : j < N) :
      |(∫⁻ y in E j,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (MCWDClassification.affineSphericalTrace ζ d J (E j)).toReal /
          (MCWDClassification.affineSphericalTrace ζ d J U).toReal| ≤
        ((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d J U).toReal)*ℓ j := by
    let : ∀ n,Fintype (I j n) := fun n => inst j n
    exact hcompare (E j) (hOpen j) (hEU j) (B j) (hB j hj) (hBU j hj) (hcl j hj) (hcore j hj)
      (I j) (c j) (L j) (hpair j hj) (hL j hj) (hvar j hj) (hcut j hj) (ℓ j) (hlen j hj) ζ d hd J htest
  rw [hRealArea,hRealTrace]
  calc
    _ = |∑ j ∈ Finset.range N,
        ((∫⁻ y in E j,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (MCWDClassification.affineSphericalTrace ζ d J (E j)).toReal /
          (MCWDClassification.affineSphericalTrace ζ d J U).toReal)| := by
      rw [Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_div]
    _ ≤ ∑ j ∈ Finset.range N,|(∫⁻ y in E j,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (MCWDClassification.affineSphericalTrace ζ d J (E j)).toReal /
          (MCWDClassification.affineSphericalTrace ζ d J U).toReal| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N,((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d J U).toReal)*ℓ j :=
      Finset.sum_le_sum (fun j hj => hlayer j (Finset.mem_range.mp hj))
    _ = _ := by rw [Finset.mul_sum]
end WanderingDynamics.PlaneMeromorphicMap
