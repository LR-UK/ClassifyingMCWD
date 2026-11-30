module
public import MCWDClassification.TargetLineSideChartCoverData
public import MCWDClassification.PhysicalTargetPreimagePartition
public import MCWDClassification.PhysicalChartTargetPieceAccounting
public import MCWDClassification.AhlforsCircleFiniteTargetExceptions
public import MCWDClassification.ActualRelativeCircleFinitePartition
@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Target-line version, with no target PolygonalCircle premise.
 Genuine GLOBAL chart-partition accounting for the ORIGINAL relative
circleL. A countable disjoint Borel PHYSICAL target partition is constructed
subordinate to the derived local side-integral charts, with exact matching
original angular preimages. Finite target/seam exceptions have derived null
source preimages. The sum counts FULL source fibres in each retained chart,
not image traces. No global finite target-edge graph, source/target partition
or TOTAL layer-length conclusion is assumed or asserted. -/
theorem forwardComponent_countable_physical_target_length_partition_of_target_lines :
    ∀
    (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L : Finset (Set ℂ)) (_hcover : frontier Ω ⊆ ⋃ B ∈ L,B)
    (_hL : ∀ B ∈ L,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P₀ : Set ℂ) (_hP₀ : P₀.Finite)
    (_harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P₀),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P₀)) p)
    (_havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (_ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    {R : ℝ} (_hR : 0 < R) (_haR : ‖a‖ < R)
    (_hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (_hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ sphere 0 R).Finite)
    (J : Finset (Set ℂ)) (_hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (_hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (_hfront : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) = ⋃ A ∈ J,A),
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun p => ENNReal.ofReal (δ p))
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
    let Q := ((f.representative '' frontier C) ∩ Ω) \ E
    ∃ (e : Q → OpenPartialHomeomorph ℂ ℂ) (ε : Q → ℝ),
      (∀ y : Q,y.val ∈ (e y).source ∧ AnalyticOnNhd ℂ (e y) (e y).source ∧
        AnalyticOnNhd ℂ (e y).symm (e y).target ∧ e y y.val = 0 ∧
        (∀ w ∈ (e y).source,w ∈ f.representative '' frontier C ↔ (e y w).re = 0) ∧
        0 < ε y ∧ (∀ v ∈ Ioo (-ε y) (ε y),(v : ℂ)*Complex.I ∈ (e y).target ∧
          (e y).symm ((v : ℂ)*Complex.I) ∈ Ω) ∧
        ∀ v ∈ Ioo (-ε y) (ε y),
          {p ∈ circleMap 0 R '' Θ | f.representative p = (e y).symm ((v : ℂ)*Complex.I)}.encard =
            (frontier C ∩ f.representative ⁻¹' {y.val}).encard) ∧
    let V := fun y : Q => (e y).source ∩ (fun w => (e y w).im) ⁻¹' Ioo (-ε y) (ε y)
    ∃ c : Set Q,c.Countable ∧ ∃ D : c → Set ℂ,
      (∀ i,MeasurableSet (D i)) ∧ (∀ i,D i ⊆ Q ∩ V i.val) ∧
      Pairwise (Disjoint on D) ∧ (⋃ i,D i) = Q ∧
      let β := fun i : c => fun v : ℝ => (e i.val).symm ((v : ℂ)*Complex.I)
      let T := fun i : c => Ioo (-ε i.val) (ε i.val) ∩ β i ⁻¹' D i
      let A := fun i : c => Θ ∩ (f.representative ∘ circleMap 0 R) ⁻¹' D i
      (∀ i,MeasurableSet (T i)) ∧ (∀ i,MeasurableSet (A i)) ∧
      (∀ i,T i ⊆ Ioo (-ε i.val) (ε i.val)) ∧ (∀ i,β i '' T i = D i) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i,A i) = Θ \ (f.representative ∘ circleMap 0 R) ⁻¹' E ∧
      (∀ φ : ℝ → ℝ≥0∞,(∫⁻ θ in Θ,φ θ) = ∑' i : c,∫⁻ θ in A i,φ θ) ∧
      TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
        ∑' i : c,∫⁻ v in T i,
          ({p ∈ circleMap 0 R '' Θ | f.representative p = β i v}.encard : ℝ≥0∞) *
            ENNReal.ofReal (2 * ‖deriv (β i) v‖ / (1 + ‖β i v‖^2)) := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let F := f.representative ∘ circleMap 0 R
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let ρ := U.indicator (fun p => ENNReal.ofReal (δ p))
  let φ := fun θ => ENNReal.ofReal |R| * ENNReal.ofReal (δ (circleMap 0 R θ))
  obtain ⟨N,hN,E,hE,hseam,hfamilies⟩ := f.forwardComponent_local_side_chart_cover_data_of_target_lines
    hn hz n hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ hdis hfront
  let Q := ((f.representative '' frontier C) ∩ Ω) \ E
  have hlocal (y : Q) := hfamilies y.val y.property.1 y.property.2
  choose e ε hprofile using hlocal
  let V := fun y : Q => (e y).source ∩ (fun w => (e y w).im) ⁻¹' Ioo (-ε y) (ε y)
  have hVo (y : Q) : IsOpen (V y) := by
    have hc : ContinuousOn (fun w => (e y w).im) (e y).source :=
      Complex.continuous_im.continuousOn.comp (e y).continuousOn (fun _ _ => mem_univ _)
    exact hc.isOpen_inter_preimage (e y).open_source isOpen_Ioo
  have hyV (y : Q) : y.val ∈ V y := by
    refine ⟨(hprofile y).1,?_⟩
    change (e y y.val).im ∈ Ioo (-ε y) (ε y)
    rw [(hprofile y).2.2.2.1]
    simpa only [Complex.zero_im,mem_Ioo,neg_lt_zero] using
      And.intro (hprofile y).2.2.2.2.2.1 (hprofile y).2.2.2.2.2.1
  have hUreg (p : ℂ) (hp : p ∈ U) : p ∈ f.regularSet := f.fatouSet_subset_validOrbitSet
    (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hp) 0
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hΘm : MeasurableSet Θ :=
    ((isClosed_frontier.measurableSet.inter hW.measurableSet).preimage
      (continuous_circleMap (0 : ℂ) R).measurable).inter measurableSet_Ioo
  have hFΘ : ContinuousOn F Θ := by
    intro θ hθ
    exact ((f.analyticOnNhd_regularSet _ (hUreg _ hθ.1.2.1)).continuousAt.comp
      (f := circleMap (0 : ℂ) R) (continuous_circleMap (0 : ℂ) R).continuousAt).continuousWithinAt
  obtain ⟨hcl,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hK : IsCompact (frontier C) := hcl.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hphysical : IsCompact (f.representative '' frontier C) := hK.image_of_continuousOn
    (f.analyticOnNhd_regularSet.mono (frontier_subset_closure.trans hreg)).continuousOn
  have hQm : MeasurableSet Q := (hphysical.isClosed.measurableSet.inter hΩ.measurableSet).diff hE.measurableSet
  let Sgood := Θ \ F ⁻¹' E
  have hSgm : MeasurableSet Sgood :=
    MCWDClassification.continuousOn_measurable_relative_preimage hΘm hFΘ hE.measurableSet.compl
  have hSgΘ : Sgood ⊆ Θ := sdiff_subset
  have hmap : MapsTo F Sgood Q := by
    intro θ hθ
    exact ⟨⟨⟨circleMap 0 R θ,hθ.1.1.1,rfl⟩,hθ.1.1.2.2⟩,hθ.2⟩
  obtain ⟨c,hc,D,hDm,hDs,hDd,hDc,hAgm,hAgd,hAgc,hsumg⟩ :=
    MCWDClassification.exists_countable_physical_chart_preimage_partition Q hQm V hVo hyV
      Sgood hSgm F (hFΘ.mono hSgΘ) hmap
  let := hc.to_subtype
  let β := fun i : c => fun v : ℝ => (e i.val).symm ((v : ℂ)*Complex.I)
  let T := fun i : c => Ioo (-ε i.val) (ε i.val) ∩ β i ⁻¹' D i
  let A := fun i : c => Θ ∩ F ⁻¹' D i
  have hpieces (i : c) := f.forwardComponent_physical_chart_target_piece_accounting
    hz n hΩ a hR hcritical (e i.val) (hprofile i.val).2.1 (hprofile i.val).2.2.1
    (hprofile i.val).2.2.2.2.1 (Ioo (-ε i.val) (ε i.val)) measurableSet_Ioo
    (fun v hv => ((hprofile i.val).2.2.2.2.2.2.1 v hv).1) (D i) (hDm i)
    (fun w hw => (hDs i hw).2)
  have hAeq (i : c) : Sgood ∩ F ⁻¹' D i = A i := by
    ext θ
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,((hDs i h.2).1).2⟩,h.2⟩
  have hAd : Pairwise (Disjoint on A) := by
    intro i j hij
    have hd : Disjoint (Sgood ∩ F ⁻¹' D i) (Sgood ∩ F ⁻¹' D j) := hAgd hij
    rw [hAeq i,hAeq j] at hd
    exact hd
  have hAc : (⋃ i,A i) = Sgood := by
    calc
      (⋃ i,A i) = ⋃ i,Sgood ∩ F ⁻¹' D i := iUnion_congr (fun i => (hAeq i).symm)
      _ = Sgood := hAgc
  have hDimage (i : c) : β i '' T i = D i := by
    apply Subset.antisymm
    · rintro w ⟨v,hv,rfl⟩
      exact hv.2
    · intro w hw
      have hd := (hDs i hw).2
      have hphy := ((hDs i hw).1).1.1
      have hre : (e i.val w).re = 0 := ((hprofile i.val).2.2.2.2.1 w hd.1).mp hphy
      have heq : e i.val w = ((e i.val w).im : ℂ)*Complex.I := by
        apply Complex.ext <;> simp [hre]
      have hβw : β i (e i.val w).im = w := by
        dsimp only [β]
        rw [← heq]
        exact (e i.val).left_inv hd.1
      refine ⟨(e i.val w).im,⟨hd.2,?_⟩,hβw⟩
      change β i (e i.val w).im ∈ D i
      rw [hβw]
      exact hw
  have hdelete := (f.forwardComponent_relative_circle_finite_target_exceptions hn hz n hΩk hΩV a hR E hE).2
  have hsource (ψ : ℝ → ℝ≥0∞) : (∫⁻ θ in Θ,ψ θ) = ∑' i : c,∫⁻ θ in A i,ψ θ := by
    refine (hdelete ψ).trans ((hsumg ψ).trans ?_)
    apply tsum_congr
    intro i
    exact congrArg (fun B : Set ℝ => ∫⁻ θ in B,ψ θ) (hAeq i)
  have hL : TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R = ∫⁻ θ in Θ,φ θ := by
    refine (f.radial_relative_frontier_spherical_length_eq_restricted_speed U W hW
      inter_subset_left hUreg a 0 R hR.le).trans (setLIntegral_congr_fun hΘm ?_)
    intro θ hθ
    exact f.enorm_deriv_stereoSphereValue_circle 0 R θ (hUreg _ hθ.1.2.1)
  refine ⟨N,hN,E,hE,hseam,e,ε,hprofile,c,hc,D,hDm,hDs,hDd,hDc,
    (fun i => (hpieces i).1),(fun i => (hpieces i).2.1),(fun i => (hpieces i).2.2.1),
    hDimage,hAd,hAc,hsource,?_⟩
  exact hL.trans ((hsource φ).trans (tsum_congr (fun i => (hpieces i).2.2.2)))

end WanderingDynamics.PlaneMeromorphicMap
