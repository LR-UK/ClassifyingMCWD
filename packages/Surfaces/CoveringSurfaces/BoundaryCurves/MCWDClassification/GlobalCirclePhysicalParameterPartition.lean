module
public import MCWDClassification.ActualCircleSeamChartAccounting
public import MCWDClassification.FiniteMeasurableAngularPartition

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Compactness of the CLOSED angular carrier, including ±pi, CONSTRUCTS a
finite source chart cover. Actual measurable pieces of the ORIGINAL open
angular support are disjointified, their physical source images partition
it without duplication, and its exact original spherical integral is the
finite sum of local physical-fibre integrals. No finite atlas, source
partition, coherent target edge system or total layer-side identity is
assumed. Different target charts are deliberately retained. -/
theorem exists_finite_circle_physical_parameter_partition
    (f : PlaneMeromorphicMap) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (C : Set ℂ) (hreg : ∀ p ∈ frontier C, p ∈ f.regularSet)
    (hd : ∀ p ∈ frontier C, deriv f.representative p ≠ 0)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hSsub : S ⊆ (Icc (-Real.pi) Real.pi ∩ circleMap c R ⁻¹' frontier C) ∩ Ioo (-Real.pi) Real.pi) :
    let T := Icc (-Real.pi) Real.pi ∩ circleMap c R ⁻¹' frontier C
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    ∃ (e : T → OpenPartialHomeomorph ℂ ℂ) (I : T → Set ℝ)
      (s : Finset T) (A : s → Set ℝ),
      (∀ θ : T, IsOpen (I θ) ∧ θ.val ∈ I θ ∧
        AnalyticOnNhd ℂ (e θ) (e θ).source ∧ AnalyticOnNhd ℂ (e θ).symm (e θ).target ∧
        f.representative (circleMap c R θ.val) ∈ (e θ).source ∧
        e θ (f.representative (circleMap c R θ.val)) = 0 ∧
        ∀ t ∈ I θ, circleMap c R t ∈ f.regularSet ∧
          f.representative (circleMap c R t) ∈ (e θ).source ∧
          (e θ (f.representative (circleMap c R t))).re = 0) ∧
      (T ⊆ ⋃ i : s, I i.val) ∧
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S ∩ I i.val) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = S ∧
      (∀ i, MeasurableSet (circleMap c R '' A i)) ∧
      Pairwise (fun i j => Disjoint (circleMap c R '' A i) (circleMap c R '' A j)) ∧
      (⋃ i, circleMap c R '' A i) = circleMap c R '' S ∧
      (∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal (δ (circleMap c R t))) =
        ∑ i : s, ∫⁻ y in {y : ℝ | (y : ℂ)*Complex.I ∈ (e i.val).target},
          ({z ∈ circleMap c R '' A i | f.representative z = (e i.val).symm ((y : ℂ)*Complex.I)}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv (fun u : ℝ => (e i.val).symm ((u : ℂ)*Complex.I)) y‖ /
              (1 + ‖(e i.val).symm ((y : ℂ)*Complex.I)‖ ^ 2)) := by
  classical
  let T := Icc (-Real.pi) Real.pi ∩ circleMap c R ⁻¹' frontier C
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let φ : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal |R| * ENNReal.ofReal (δ (circleMap c R t))
  have hT : IsCompact T := isCompact_Icc.inter_right
    (isClosed_frontier.preimage (continuous_circleMap c R))
  have hlocal : ∀ θ : T, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (I : Set ℝ),
      IsOpen I ∧ θ.val ∈ I ∧ AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      f.representative (circleMap c R θ.val) ∈ e.source ∧
      e (f.representative (circleMap c R θ.val)) = 0 ∧
      (∀ t ∈ I, circleMap c R t ∈ f.regularSet ∧ f.representative (circleMap c R t) ∈ e.source ∧
        (e (f.representative (circleMap c R t))).re = 0) ∧
      ∀ B : Set ℝ, MeasurableSet B → B ⊆ I → B ⊆ Ioo (-Real.pi) Real.pi →
        (∫⁻ t in B, φ t) =
          ∫⁻ y in {y : ℝ | (y : ℂ)*Complex.I ∈ e.target},
            ({z ∈ circleMap c R '' B | f.representative z = e.symm ((y : ℂ)*Complex.I)}.encard : ℝ≥0∞) *
              ENNReal.ofReal (2 * ‖deriv (fun u : ℝ => e.symm ((u : ℂ)*Complex.I)) y‖ /
                (1 + ‖e.symm ((y : ℂ)*Complex.I)‖ ^ 2)) := by
    intro θ
    obtain ⟨e, he, hei, hp, hz, I, hIo, hθI, _, _, _, hregular, haccount⟩ :=
      f.exists_actual_circle_physical_chart_arbitrary_centre c hR
        (hreg _ θ.property.2) (hd _ θ.property.2)
    exact ⟨e, I, hIo, hθI, he, hei, hp, hz, hregular, haccount⟩
  choose e I hIo hθI he hei hp hz hregular haccount using hlocal
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover I hIo (by
    intro θ hθ
    exact mem_iUnion.mpr ⟨⟨θ, hθ⟩, hθI ⟨θ, hθ⟩⟩)
  have hcoverT : T ⊆ ⋃ i : s, I i.val := by
    intro t ht
    obtain ⟨θ, hθs, htθ⟩ := mem_iUnion₂.mp (hs ht)
    exact mem_iUnion.mpr ⟨⟨θ, hθs⟩, htθ⟩
  have hcoverS : S ⊆ ⋃ i : s, I i.val := by
    intro t ht
    obtain ⟨θ, hθs, htθ⟩ := mem_iUnion₂.mp (hs (hSsub ht).1)
    exact mem_iUnion.mpr ⟨⟨θ, hθs⟩, htθ⟩
  obtain ⟨A, hAm, hAs, hAd, hAc, hsum⟩ :=
    MCWDClassification.exists_finite_measurable_angular_partition S hS
      (fun i : s => I i.val) (fun i => (hIo i.val).measurableSet) hcoverS
  have hSang : S ⊆ Ioo (-Real.pi) Real.pi := hSsub.trans inter_subset_right
  have hγinj : InjOn (circleMap c R) S :=
    (injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)).mono (hSang.trans Ioo_subset_Ico_self)
  have himages (i : s) : MeasurableSet (circleMap c R '' A i) :=
    (hAm i).image_of_continuousOn_injOn (continuous_circleMap c R).continuousOn
      (hγinj.mono ((hAs i).trans inter_subset_left))
  have himaged : Pairwise (fun i j => Disjoint (circleMap c R '' A i) (circleMap c R '' A j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨t, ht, htz⟩ ⟨u, hu, huz⟩
    have htu : t = u := hγinj (hAs i ht).1 (hAs j hu).1 (htz.trans huz.symm)
    exact disjoint_left.mp (hAd hij) ht (htu.symm ▸ hu)
  have himagec : (⋃ i, circleMap c R '' A i) = circleMap c R '' S := by
    rw [← image_iUnion, hAc]
  refine ⟨e, I, s, A, (fun θ => ⟨hIo θ, hθI θ, he θ, hei θ, hp θ, hz θ, hregular θ⟩),
    hcoverT, hAm, hAs, hAd, hAc, himages, himaged, himagec, ?_⟩
  calc
    (∫⁻ t in S, φ t) = ∑ i : s, ∫⁻ t in A i, φ t := hsum φ
    _ = _ := Finset.sum_congr rfl (fun i _ => haccount i.val (A i) (hAm i)
      (fun t ht => (hAs i ht).2) ((hAs i).trans (inter_subset_left.trans hSang)))

end WanderingDynamics.PlaneMeromorphicMap


