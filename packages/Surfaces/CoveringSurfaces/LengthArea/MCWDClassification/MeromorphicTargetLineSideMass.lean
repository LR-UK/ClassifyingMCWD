module
public import MCWDClassification.RegularPhysicalImageSideMass
public import MCWDClassification.MeromorphicTargetLinePhysicalImage
public import MCWDClassification.ActualRelativeBoundaryFibre
public import MCWDClassification.MeromorphicRadialCutExhaustion
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators ENNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The original-radius canonical two-bank mass theorem factored through
ordinary target extending lines and finite analytic corner data. No target
PolygonalCircle is needed. The source-point/angular fibres, all physical
inverse branches and the exact missing-side mass are still derived. -/
theorem forwardComponent_physical_relative_local_side_mass_of_target_lines :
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
            (B = {p ∈ frontier C ∩ W | f.representative p = y₀}) ∧
            (B = {p ∈ circleMap 0 R '' Θ | f.representative p = y₀}) ∧
            ∀ l ∈ P.lower,∀ r ∈ P.upper,
              (∑ j ∈ Finset.range N,
                ((if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C l then (ENNReal.ofReal (2 * ‖deriv (fun v : ℝ => e.symm ((v : ℂ)*Complex.I)) 0‖ / (1 + ‖e.symm 0‖^2))) else 0) +
                 (if ¬ (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C y₀ ∧
                      (j+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C r then (ENNReal.ofReal (2 * ‖deriv (fun v : ℝ => e.symm ((v : ℂ)*Complex.I)) 0‖ / (1 + ‖e.symm 0‖^2))) else 0))) =
                ({p ∈ circleMap 0 R '' Θ | f.representative p = y₀}.encard : ℝ≥0∞) * (ENNReal.ofReal (2 * ‖deriv (fun v : ℝ => e.symm ((v : ℂ)*Complex.I)) 0‖ / (1 + ‖e.symm 0‖^2))) := by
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
  have hfibre := f.forwardComponent_relative_boundary_fibre_eq_original_angular_fibre
    hn hz n hΩ hΩk hΩV a hR y₀ hy.2 hyseam
  have hcard : (Fintype.card ↥(frontier C ∩ f.representative ⁻¹' {y₀}) : ℝ≥0∞) =
      ({p ∈ circleMap 0 R '' Θ | f.representative p = y₀}.encard : ℝ≥0∞) :=
    (MCWDClassification.finite_named_fibre_card_toENNReal hB).trans
      (congrArg (fun K : Set ℂ => (K.encard : ℝ≥0∞)) hfibre.2)
  refine ⟨e,hye,he,hei,he0,haxis,hB,O,q,t,hO,hyO,hpair,hbranches,hfull,hgerm,
    σ,P,hPsub,hPtargets,hLconn,hRconn,hside,hleft,hright,hedge,hfibre.1,hfibre.2,?_⟩
  intro l hl r hr
  let speed : ℝ≥0∞ := ENNReal.ofReal
    (2 * ‖deriv (fun v : ℝ => e.symm ((v : ℂ)*Complex.I)) 0‖ /
      (1 + ‖e.symm 0‖^2))
  exact (hmass l hl r hr speed).trans (congrArg (fun v : ℝ≥0∞ => v * speed) hcard)

end WanderingDynamics.PlaneMeromorphicMap


