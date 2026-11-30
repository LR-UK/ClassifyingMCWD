module
public import MCWDClassification.FixedTargetNativeAdmissibleRadiusMean
public import MCWDClassification.ActualFiniteLayerCurveMetricFactory
public import MCWDClassification.PrescribedShrinkingRadiusSequence
public import MCWDClassification.FiniteLayerSummedBankCircleBudget
public import MCWDClassification.FiniteVariationRealBudgetConversion
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology Graph BigOperators ENNReal NNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- CLEAN TARGET-FIRST actual local mean. The native graph is selected
once internally; actual canonical curves, occupied-bank/vertex-circle
variation totals and literal REAL lengths are DERIVED. No curve, metric,
mean, principal or graph-length premise remains. The independent mean
cutoff is respected and the bound uses the ORIGINAL native free circleL. -/
theorem fixed_target_actual_native_original_coverage_mean
    (Target : TopologicalSpace.Opens ℂ) (hcTarget : IsConnected (Target : Set ℂ)) (hTargetk : IsCompact (closure (Target : Set ℂ)))
    (bTarget : Finset (Set ℂ)) (hTJ : ∀ B ∈ bTarget,TauCeti.IsJordanCurve B)
    (hTdis : ∀ B ∈ bTarget,∀ B' ∈ bTarget,B ≠ B' → Disjoint B B')
    (hfrontTarget : frontier (Target : Set ℂ) = ⋃ B ∈ bTarget,B)
    (Ttarget : Finset (frontier (Target : Set ℂ))) (Ktarget Ktarget' : NNReal)
    (eTarget : frontier (Target : Set ℂ) → ℂ ≃ₜ ℂ) (Vtarget : frontier (Target : Set ℂ) → Set ℂ) (δtarget : ℝ)
    (hKt1 : 1 ≤ Ktarget) (hKti1 : 1 ≤ Ktarget') (hδtarget : 0 < δtarget)
    (hchartsTarget : ∀ i ∈ Ttarget,LipschitzWith Ktarget (eTarget i) ∧ LipschitzWith Ktarget' (eTarget i).symm ∧
      IsOpen (Vtarget i) ∧ (∀ w ∈ Vtarget i,w ∈ frontier (Target : Set ℂ) ↔ (eTarget i w).im = 0) ∧
      (∀ w ∈ Vtarget i,w ∈ (Target : Set ℂ) ↔ 0 < (eTarget i w).im))
    (hcoverTarget : ∀ z ∈ frontier (Target : Set ℂ),∃ i ∈ Ttarget,ball z δtarget ⊆ Vtarget i) :
    ∃ α : ℝ,0 < α ∧ ∃ β : ℝ,0 < β ∧
    ∀
    (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (_hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (_hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (_hfront : frontier Ω = ⋃ B ∈ s,B)
    (_hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (_havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (_hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (_harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (_hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (_hpair : Pairwise (Disjoint on A))
    (_hAavoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (_hΩconnected : IsConnected Ω) (_hAΩ : ∀ i,A i ⊆ closure Ω)
    (_hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (l u : ℂ) (_hl : l ∈ Ω \ ⋃ i,A i) (_hu : u ∈ Ω \ ⋃ i,A i)
    (_hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (_htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (_hCells : ∀ y ∈ Ω \ ⋃ i,A i,
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) l ∨
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) u)
    (a : ℂ) {R : ℝ} (_hR : 0 < R)
    (_hcritical : ∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0)
    (_hfinite : ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite)
    (x : ℂ) (hx : x ∈ (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i)))
    (J : Finset (Set ℂ)) (_hJsource : ∀ B ∈ J,TauCeti.IsJordanCurve B)
    (_hdisSource : ∀ B ∈ J,∀ B' ∈ J,B ≠ B' → Disjoint B B')
    (_hfrontSource : frontier (connectedComponentIn ((connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i))) x) = ⋃ B ∈ J,B),
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let D := connectedComponentIn (C \ K) x
    let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
    let ρ := U.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
    let freeLength := TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R
    let plane := EremenkosConjecture.complexPlaneHomeomorph
    ∀ (T₀ : ι → Finset (Set Plane)) (F₀ : Finset (Set Plane)),
      (∀ i,(⋃ B ∈ T₀ i,B) = plane '' (closure C ∩ f.representative ⁻¹' A i)) →
      (⋃ B ∈ F₀,B) = plane '' K → (∀ B ∈ F₀,∃ i,B ∈ T₀ i) →
      (∀ B ∈ F₀,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ plane '' frontier C ∧ q ∈ plane '' frontier C ∧ B \ {p,q} ⊆ plane '' C) →
      (∀ B ∈ F₀,∀ B' ∈ F₀,B ≠ B' → Disjoint B B') →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
        (∀ B S,Q.Inc B S ↔ B ∈ F₀ ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (plane.symm '' B) ⊆ frontier S) →
        ∀ (_hCell : Δ = (Target : Set ℂ)),
        let S₀ := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
    ∀ i₀ : ι,
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier Δ) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ Δ) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫ z in D,(NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) /
          (∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∑ B ∈ (T₀ i₀).filter (fun B => Q.Inc B S₀),
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r)
            (f.representative '' (plane.symm '' B))).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal)| ≤
        ((4*(α*Real.pi))/(∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          β/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * freeLength.toReal := by
  classical
  obtain ⟨α,hα,β,hβ,hAll⟩ := fixed_target_native_canonical_curves_mean_any_shrinking_radii
    Target hcTarget hTargetk bTarget hTJ hTdis hfrontTarget Ttarget Ktarget Ktarget' eTarget Vtarget δtarget
    hKt1 hKti1 hδtarget hchartsTarget hcoverTarget
  refine ⟨α,hα,β,hβ,?_⟩
  intro f hn z hz n ι inst Ω hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc
    hinterior hpair hAavoid hΩconnected hAΩ hends l u hl hu hne htraces hCells a R hR
    hcritical hfinite x hx J hJsource hdisSource hfrontSource
  dsimp only
  intro T₀ F₀ hTi hF hlabels hproper hSourceFpair haxis Q hQV hQInc hCell
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  let S := f.representative '' frontier D
  let density := U.indicator (fun v => ENNReal.ofReal
    (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
  let freeLength := TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator density) 0 R
  have hΔo : IsOpen Δ := by
    change IsOpen (connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x))
    rw [hCell]
    exact Target.isOpen
  let plane := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : plane.symm '' (plane '' A i) = A i := plane.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image plane.symm.continuous)).isClosed
  have hAclosed : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  obtain ⟨_Nopen,_hNopen,hOpen,_hArea,_hTrace⟩ :=
    f.forwardComponent_native_piece_open_area_and_original_trace_layers hn hz n hΩ hΩk hΩV a R
      (⋃ i,A i) hAclosed x hx
  obtain ⟨_Nnative,_hNnative,_E,_hE,hNative⟩ := hAll f hn hz n
    hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair hAavoid
    hΩconnected hAΩ hends l u hl hu hne htraces hCells a hR hcritical hfinite x hx J
    hJsource hdisSource hfrontSource T₀ F₀ hTi hF hlabels hproper hSourceFpair haxis Q hQV hQInc hCell
  obtain ⟨V,G,F,hFG,_hZV,_hEV,hGcover,hGtopo,hGpair,_hGreg,_hGclass,hFrel,_hFpair,_hFcover,
    frame,hFrame,_m,L,hMeasured,hFinite,_hLength,H,hH,_HP,_hHP,_hWindows,_hSequence,hMeanFactory,hBank⟩ := hNative ∅
  intro i₀
  obtain ⟨M,_hM,Zc,hZc,Rgeom,hRgeom,hGeometry⟩ := hMeanFactory i₀
  let W : ℕ → Set ℂ := fun k => Δ ∩ {y | (k+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
  have hMetric := actual_finite_layer_relative_curve_metric_factory hΔo V G F hFG
    (fun B hB => (hGtopo B hB).1) hGcover hGpair frame hFrame hFrel H
    (fun k => (hH k).1) W L (fun j => (hMeasured j).2.2.1) freeLength hBank M
    (fun k => hOpen k.val) (fun _ => inter_subset_left)
    (fun k => (hH (k.val+1)).2.1) Zc hZc
  let ε := fun t : ℕ => 1/((t : ℝ)+1)
  have hε (t : ℕ) : 0 < ε t := by dsimp only [ε];positivity
  choose Rmetric hRmetric hMetricWidths using fun t => hMetric (ε t) (hε t)
  obtain ⟨radii,hradii,hradiiLim⟩ := exists_positive_shrinking_radii_below_stage_windows
    Rgeom hRgeom Rmetric hRmetric
  obtain ⟨geometryWidths,hgeometryWidths,hRegions⟩ :=
    hGeometry radii (fun t => ⟨(hradii t).1,(hradii t).2.1⟩) hradiiLim
  choose metricWidths hmetricWidths hMetricData using fun t =>
    hMetricWidths t (radii t) ⟨(hradii t).1,(hradii t).2.2⟩
  let width := fun t => min (geometryWidths t) (metricWidths t)
  have hWidthGeometry (t : ℕ) : width t ∈ Ioc 0 (geometryWidths t) :=
    ⟨lt_min (hgeometryWidths t) (hmetricWidths t),min_le_left _ _⟩
  have hWidthMetric (t : ℕ) : width t ∈ Ioc 0 (metricWidths t) :=
    ⟨lt_min (hgeometryWidths t) (hmetricWidths t),min_le_right _ _⟩
  obtain ⟨curves,hB,_hCore,hMean⟩ := hRegions width hWidthGeometry
  let CurveIdx : Fin M → ℕ → Type := fun k t => (curves k t).index
  let : ∀ k t,Fintype (CurveIdx k t) := fun k t => (curves k t).finiteIndex
  let variation : ∀ (k : Fin M) (t : ℕ),CurveIdx k t → ℝ≥0∞ := fun k t i =>
    eVariationOn (fun s => NoWanderingDomains.stereoEmbed (((curves k t).curve i).trace s : OnePoint ℂ)) univ
  let upperBudget := fun t => freeLength.toReal+(M : ℝ)*ε t+
    (8*Real.pi*(∑ k : Fin M,((Zc k).card : ℝ)))*radii t
  have hTotal (t : ℕ) : (∑ k : Fin M,∑ i,variation k t i) ≤ ENNReal.ofReal (upperBudget t) := by
    have hActual := hMetricData t (width t) (hWidthMetric t)
      (fun k => (hB k t).2.2) (fun k => curves k t)
    have hDictionary := finite_level_summed_bank_circle_budget_eq_ofReal Zc freeLength hFinite.ne
      (ε t) (radii t) (hε t).le (hradii t).1.le
    have hRhs : freeLength+(M : ℝ≥0∞)*ENNReal.ofReal (ε t)+
        (∑ k : Fin M,∑ _p : Zc k,∑ _s : Bool,ENNReal.ofReal (4*Real.pi*radii t)) =
        ENNReal.ofReal (upperBudget t) := by
      simpa only [upperBudget,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
        Fintype.card_bool,nsmul_eq_mul] using hDictionary
    exact hRhs ▸ hActual
  have hUpper := finite_level_bank_circle_real_budget_asymptotic Zc freeLength radii hradiiLim
  obtain ⟨_hFiniteVariation,hNonneg,hExact,_hRealTotal,hAsymptotic⟩ :=
    finite_level_ennreal_asymptotic_real_budgets CurveIdx variation upperBudget freeLength.toReal
      ENNReal.toReal_nonneg hTotal hUpper
  exact hMean (fun k t i => (variation k t i).toReal) hNonneg
    (fun k t i => (hExact k t i).ge) freeLength.toReal ENNReal.toReal_nonneg hAsymptotic
end WanderingDynamics.PlaneMeromorphicMap
