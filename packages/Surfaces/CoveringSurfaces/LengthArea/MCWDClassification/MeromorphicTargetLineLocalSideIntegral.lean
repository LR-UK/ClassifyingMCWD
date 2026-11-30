module
public import MCWDClassification.PhysicalChartLocalSideIntegral
public import MCWDClassification.MeromorphicTargetLineSideMass
@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology BigOperators ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Target-line version, with no target PolygonalCircle premise.
 Derive local canonical TWO-side INTEGRAL accounting on the SAME actual
cut and ONE genuine physical target chart. The interval, actual measurable
source support, named nearby full-fibre transport and true 1D Jacobian are
all constructed. No common-edge, side-count, source/target partition or
length equality is an input; doubled missing-edge sides remain separate.
There is no assertion of a global target partition or total layer length. -/
theorem forwardComponent_physical_local_side_integral_of_target_lines :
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
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
      ∀ y₀ ∈ (f.representative '' frontier C) ∩ Ω, y₀ ∉ E →
      ∃ e : OpenPartialHomeomorph ℂ ℂ, y₀ ∈ e.source ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        e y₀ = 0 ∧ (∀ w ∈ e.source, w ∈ f.representative '' frontier C ↔ (e w).re = 0) ∧
      let B := frontier C ∩ f.representative ⁻¹' {y₀}
      ∃ hB : B.Finite,
      letI := hB.fintype
      ∃ (O : Set ℂ) (q t : B → OpenPartialHomeomorph ℂ ℂ),
        IsOpen O ∧ y₀ ∈ O ∧ Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
        (∀ p : B,p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f.representative ∧
          AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target ∧
          (t p).source = (q p).target ∧ t p y₀ = 0 ∧ O ⊆ (q p).target ∧
          ∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative (C ∩ (q p).source) y =
            if (t p y).re < 0 then 1 else 0) ∧
        (∀ y ∈ O,MCWDClassification.fibreMultiplicity f.representative C y =
          MCWDClassification.fibreMultiplicity f.representative C y₀ +
            ∑ p : B,(if (t p y).re < 0 then (1 : ℕ∞) else 0)) ∧
        (∀ p : B, ∀ᶠ w in 𝓝 y₀,
          w ∈ f.representative '' (frontier C ∩ (q p).source) ↔
            w ∈ f.representative '' frontier C) ∧
          ∃ (σ : B → Bool) (P : MCWDClassification.TwoSidedCurvePlaque (f.representative '' frontier C) y₀),
            P.neighborhood ⊆ (O ∩ Ω) ∩ e.source ∧ (∀ p,P.neighborhood ⊆ (q p).target) ∧
            IsConnected P.lower ∧ IsConnected P.upper ∧
            (∀ p,∀ w ∈ P.neighborhood,(t p w).re < 0 ↔
              if σ p then w ∈ P.lower else w ∈ P.upper) ∧
            (∀ l ∈ P.lower,MCWDClassification.fibreMultiplicity f.representative C l =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)) ∧
            (∀ r ∈ P.upper,MCWDClassification.fibreMultiplicity f.representative C r =
              MCWDClassification.fibreMultiplicity f.representative C y₀ +
                ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)) ∧
            (∀ x ∈ (f.representative '' frontier C) ∩ P.neighborhood,MCWDClassification.fibreMultiplicity f.representative C x =
              MCWDClassification.fibreMultiplicity f.representative C y₀) ∧
            (∀ l ∈ P.lower,∀ r ∈ P.upper,∀ w : ℝ≥0∞,
              (∑ j ∈ Finset.range N,
                ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then w else 0) +
                 (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then w else 0))) =
                (Fintype.card B : ℝ≥0∞) * w) ∧
    let G := circleMap (0 : ℂ) R ⁻¹' (U ∩ f.representative ⁻¹' e.source)
    let h : ℝ → ℝ := fun θ => (e (f.representative (circleMap 0 R θ))).im
    let β : ℝ → ℂ := fun v => e.symm ((v : ℂ)*Complex.I)
    ∃ ε : ℝ, 0 < ε ∧
      (∀ v ∈ Ioo (-ε) ε,(v : ℂ)*Complex.I ∈ e.target ∧ β v ∈ P.neighborhood ∧ β v ≠ f.representative (circleMap 0 R Real.pi)) ∧
      let S := Θ ∩ (G ∩ h ⁻¹' Ioo (-ε) ε)
      MeasurableSet S ∧ S ⊆ Θ ∧
      (∀ v ∈ Ioo (-ε) ε,{p ∈ circleMap 0 R '' Θ | f.representative p = β v}.encard =
        (frontier C ∩ f.representative ⁻¹' {y₀}).encard) ∧
      ∀ l ∈ P.lower,∀ r ∈ P.upper,
        (∫⁻ θ in S,ENNReal.ofReal |R| * ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) (circleMap 0 R θ))) =
        ∫⁻ v in Ioo (-ε) ε,∑ j ∈ Finset.range N,
          ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C (β v) ∧
                (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then
              ENNReal.ofReal (2 * ‖deriv β v‖ / (1+‖β v‖^2)) else 0) +
           (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C (β v) ∧
                (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then
              ENNReal.ofReal (2 * ‖deriv β v‖ / (1+‖β v‖^2)) else 0)) := by
  intro f hn z hz n Ω hΩ hΩk hΩV L hcover hL P₀ hP₀ harcs havoid a ha R hR haR hcritical hfinite J hJ hdis hfront
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr
    ⟨ha,by simpa only [mem_ball,dist_zero_right] using haR⟩
  obtain ⟨hK,hreg,_⟩ :=
    f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  obtain ⟨T,E₀,_,hE₀,hTE,hsource,himage,_⟩ :=
    f.forwardComponent_radial_cut_physical_image_regular_off_finite_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL P₀ hP₀ harcs havoid a hR hcritical hfinite
  obtain ⟨N,hN,E₁,hE₁,hfamilies⟩ :=
    f.exists_physical_image_local_canonical_side_mass hn C hC hCc hK hreg
      J hJ hdis hfront T E₀ hE₀ hTE hsource himage Ω hΩ
  refine ⟨N,hN,insert (f.representative (circleMap 0 R Real.pi)) E₁,
    hE₁.insert _,Set.mem_insert _ _,?_⟩
  intro y₀ hy hyE
  have hyE₁ : y₀ ∉ E₁ := fun h => hyE (Set.mem_insert_of_mem _ h)
  have hyseam : y₀ ≠ f.representative (circleMap 0 R Real.pi) := by
    intro h
    exact hyE (Set.mem_insert_iff.mpr (Or.inl h))
  obtain ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hleft,hright,hedge,hmass⟩ := hfamilies y₀ hy hyE₁
  let := hB.fintype
  have hmassE : ∀ l ∈ P.lower,∀ r ∈ P.upper,∀ speed : ℝ≥0∞,
      (∑ j ∈ Finset.range N,
        ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
              (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then speed else 0) +
         (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
              (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then speed else 0))) =
        ((frontier C ∩ f.representative ⁻¹' {y₀}).encard : ℝ≥0∞) * speed := by
    intro l hl r hr speed
    exact (hmass l hl r hr speed).trans (congrArg (fun v : ℝ≥0∞ => v * speed)
      (MCWDClassification.finite_named_fibre_card_toENNReal hB))
  have hlocal := f.relative_physical_chart_local_side_integral hn hz n hΩ hΩk hΩV a hR hcritical
    C rfl y₀ hy.2 hyseam e hye he hei he0 haxis hB q
    (fun p => (hbranches p).2.1) (fun p => (hbranches p).1) hpair hgerm P
    (fun w hw => (hPsub hw).1.2) N hedge hmassE
  exact ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hleft,hright,hedge,hmass,hlocal⟩

end WanderingDynamics.PlaneMeromorphicMap
