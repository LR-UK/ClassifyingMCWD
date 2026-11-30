module
public import MCWDClassification.GlobalCirclePhysicalParameterPartition
public import MCWDClassification.MeromorphicActualCutSphericalLength
public import MCWDClassification.MeromorphicNoncriticalCofinalCuts

@[expose] public section
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- For the SAME actual good radial cut, derive full-frontier regularity
and noncriticality, cover the CLOSED angular carrier (including seams) by
finitely many constructed local charts, then partition the ORIGINAL
relative angular support. The original circleL is EXACTLY the finite sum
of the local physical-fibre integrals. No source/target partition, finite
atlas or total layer-side identity is assumed. Target charts may overlap. -/
theorem forwardComponent_relative_circle_length_finite_physical_partition
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ p ∈ (f.forwardComponent z n : Set ℂ), ‖p‖ = R → deriv f.representative p ≠ 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let S := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let T := Icc (-Real.pi) Real.pi ∩ circleMap (0 : ℂ) R ⁻¹' frontier C
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    ∃ (e : T → OpenPartialHomeomorph ℂ ℂ) (I : T → Set ℝ)
      (s : Finset T) (A : s → Set ℝ),
      (∀ θ : T, IsOpen (I θ) ∧ θ.val ∈ I θ ∧
        AnalyticOnNhd ℂ (e θ) (e θ).source ∧ AnalyticOnNhd ℂ (e θ).symm (e θ).target ∧
        f.representative (circleMap (0 : ℂ) R θ.val) ∈ (e θ).source ∧
        e θ (f.representative (circleMap (0 : ℂ) R θ.val)) = 0 ∧
        ∀ t ∈ I θ, circleMap (0 : ℂ) R t ∈ f.regularSet ∧
          f.representative (circleMap (0 : ℂ) R t) ∈ (e θ).source ∧
          (e θ (f.representative (circleMap (0 : ℂ) R t))).re = 0) ∧
      (T ⊆ ⋃ i : s, I i.val) ∧
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S ∩ I i.val) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = S ∧
      (∀ i, MeasurableSet (circleMap (0 : ℂ) R '' A i)) ∧
      Pairwise (fun i j => Disjoint (circleMap (0 : ℂ) R '' A i) (circleMap (0 : ℂ) R '' A j)) ∧
      (⋃ i, circleMap (0 : ℂ) R '' A i) = circleMap (0 : ℂ) R '' S ∧
      TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
        ∑ i : s, ∫⁻ y in {y : ℝ | (y : ℂ)*Complex.I ∈ (e i.val).target},
          ({z ∈ circleMap (0 : ℂ) R '' A i | f.representative z = (e i.val).symm ((y : ℂ)*Complex.I)}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv (fun u : ℝ => (e i.val).symm ((u : ℂ)*Complex.I)) y‖ /
              (1 + ‖(e i.val).symm ((y : ℂ)*Complex.I)‖ ^ 2)) := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let T := Icc (-Real.pi) Real.pi ∩ circleMap (0 : ℂ) R ⁻¹' frontier C
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hclW := f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV
  have hKU : frontier C ⊆ U := by
    intro p hp
    have hh : p ∈ closure W := closure_mono hCW (frontier_subset_closure hp)
    exact (hclW ▸ hh).1
  have hUreg : U ⊆ f.regularSet := by
    intro p hp
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp) 0
  have hfrontreg : ∀ p ∈ frontier C, p ∈ f.regularSet := fun _ hp => hUreg (hKU hp)
  have hfrontd : ∀ p ∈ frontier C, deriv f.representative p ≠ 0 :=
    f.forwardComponent_radial_cut_frontier_noncritical hn hz n hΩ hΩk hΩV havoid a R hcircle
  have hSm : MeasurableSet S :=
    ((isClosed_frontier.measurableSet.inter hW.measurableSet).preimage
      (continuous_circleMap (0 : ℂ) R).measurable).inter measurableSet_Ioo
  have hSsub : S ⊆ T ∩ Ioo (-Real.pi) Real.pi := by
    intro t ht
    exact ⟨⟨Ioo_subset_Icc_self ht.2, ht.1.1⟩, ht.2⟩
  obtain ⟨e, I, s, A, hprofiles, hcoverT, hAm, hAs, hAd, hAc, himages, himaged, himagec, hsum⟩ :=
    f.exists_finite_circle_physical_parameter_partition 0 hR C hfrontreg hfrontd S hSm hSsub
  have hL : TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
      ∫⁻ t in S, ENNReal.ofReal |R| * ENNReal.ofReal (δ (circleMap (0 : ℂ) R t)) := by
    refine (f.radial_relative_frontier_spherical_length_eq_restricted_speed U W hW
      inter_subset_left hUreg a 0 R hR.le).trans ?_
    apply setLIntegral_congr_fun hSm
    intro t ht
    exact f.enorm_deriv_stereoSphereValue_circle 0 R t (hUreg ht.1.2.1)
  refine ⟨e, I, s, A, hprofiles, hcoverT, hAm, hAs, hAd, hAc, himages, himaged, himagec, ?_⟩
  exact hL.trans hsum

end WanderingDynamics.PlaneMeromorphicMap
