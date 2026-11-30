module
public import MCWDClassification.FixedTargetActualNativeCoverageMean
public import MCWDClassification.BothCellTargetMetricAtlas
public import MCWDClassification.BothCellCommonAffineTests
public import MCWDClassification.ActualTargetAffineMeanConstants
public import MCWDClassification.MeromorphicAllGoodRadiiPrincipal
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies MCWDClassification
open scoped Topology Graph ENNReal BigOperators
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual strong-q target has a uniform ORIGINAL principal estimate.
Both target atlases and common affine tests are selected before source R;
the derived actual metric mean supplies all physical-source comparisons.
No mean, metric, source certificate or principal estimate is assumed. -/
theorem forwardComponent_strong_q_target_principal
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (hCells : connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
      {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) u}) (a : ℂ)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ sphereComplement Ω,
      ∃ y ∈ sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (sphereComplement Ω) x)
    (hSourceFinite : sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    (hq : 2 < Fintype.card ι) :
    ∃ h : ℝ,∃ N : Set ℝ,volume N = 0 ∧ ∀ R : ℝ,0 < R → R ∉ N → ‖a‖ < R →
      let U := (f.forwardComponent z n : Set ℂ)
      let W := U ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
      let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
      let ρ := U.indicator (fun y => ENNReal.ofReal (δ y))
      let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R
      (∫ y in C,δ y^2) ≤ 12*(∫⁻ y in Ω,σ y).toReal*
          ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) + h*L.toReal := by
  classical
  let cellL := connectedComponentIn (Ω \ ⋃ i,A i) l
  let cellR := connectedComponentIn (Ω \ ⋃ i,A i) u
  have hAtlas := both_target_cells_derived_uniform_metric_atlas hΩ hΩc hΩk s hJ hdis hfront hPoly
    A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces
  obtain ⟨hoL,hcL,hkL,bL,hbL,hJL,hdL,TL,KL,KiL,eL,VL,δL,hKL,hKiL,hδL,hchartsL,hcoverL⟩ :=
    hAtlas l (by simp)
  obtain ⟨hoR,hcR,hkR,bR,hbR,hJR,hdR,TR,KR,KiR,eR,VR,δR,hKR,hKiR,hδR,hchartsR,hcoverR⟩ :=
    hAtlas u (by simp)
  let TargetL : TopologicalSpace.Opens ℂ := ⟨cellL,hoL⟩
  let TargetR : TopologicalSpace.Opens ℂ := ⟨cellR,hoR⟩
  obtain ⟨αL,hαL,βL,hβL,hMeanL⟩ := fixed_target_actual_native_original_coverage_mean
    TargetL hcL hkL bL hJL hdL hbL.symm TL KL KiL eL VL δL hKL hKiL hδL hchartsL hcoverL
  obtain ⟨αR,hαR,βR,hβR,hMeanR⟩ := fixed_target_actual_native_original_coverage_mean
    TargetR hcR hkR bR hJR hdR hbR.symm TR KR KiR eR VR δR hKR hKiR hδR hchartsR hcoverR
  have hTests := both_target_cells_common_original_affine_tests hΩ hΩc hΩk s hJ hdis hfront hPoly
    A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces (E := ∅) Set.finite_empty
  choose ζ hζ _hζE d hd r hr hbase _htracePos _htraceFin hshift using hTests
  let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
  let areas : Bool → ℝ := fun j => if j then (∫⁻ y in cellR,σ y).toReal else (∫⁻ y in cellL,σ y).toReal
  let alphas : Bool → ℝ := fun j => if j then αR else αL
  let betas : Bool → ℝ := fun j => if j then βR else βL
  have hAL := bounded_open_spherical_area_pos_finite hoL hcL.nonempty hkL
  have hAR := bounded_open_spherical_area_pos_finite hoR hcR.nonempty hkR
  have hAreas (j : Bool) : 0 < areas j := by
    cases j with
    | false => exact ENNReal.toReal_pos hAL.1.ne' hAL.2.ne
    | true => exact ENNReal.toReal_pos hAR.1.ne' hAR.2.ne
  have hAlphas (j : Bool) : 0 < alphas j := by cases j <;> assumption
  have hBetas (j : Bool) : 0 < betas j := by cases j <;> assumption
  obtain ⟨H,hH,_hFullTrace,hCoeff⟩ := exists_uniform_target_actual_affine_mean_constant
    areas alphas betas hAreas hAlphas hBetas ζ d r hd hr
  have hCellCases (y : ℂ) (hy : y ∈ Ω \ ⋃ i,A i) :
      connectedComponentIn (Ω \ ⋃ i,A i) y = cellL ∨
      connectedComponentIn (Ω \ ⋃ i,A i) y = cellR := by
    have hm : connectedComponentIn (Ω \ ⋃ i,A i) y ∈
        connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) := ⟨y,hy,rfl⟩
    rw [hCells] at hm
    simpa only [mem_insert_iff,mem_singleton_iff] using hm
  have hStep (r₀ : ℝ) (hr₀ : 0 < r₀) :
      ∃ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) ∧ ∀ j,t j ∈ Ioo (0 : ℝ) r₀ := by
    let t := fun j : ℕ => (r₀/2)*(1/((j : ℝ)+1))
    refine ⟨t,?_,?_⟩
    · have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => r₀/2) atTop (𝓝 (r₀/2))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero] using (hh : Tendsto t atTop (𝓝 ((r₀/2)*0)))
    · intro j
      refine ⟨mul_pos (half_pos hr₀) (by positivity),?_⟩
      have hInv : 1/((j : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))])
      calc
        _ ≤ (r₀/2)*1 := mul_le_mul_of_nonneg_left hInv (half_pos hr₀).le
        _ < r₀ := by linarith
  have hLocal : ∀ R : ℝ,0 < R → ‖a‖ < R →
      let U := (f.forwardComponent z n : Set ℂ)
      let W := U ∩ f.representative ⁻¹' Ω
      let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
      let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
      let plane := EremenkosConjecture.complexPlaneHomeomorph
      (∀ v ∈ U,‖v‖ = R → deriv f.representative v ≠ 0) →
      (∀ b : ℂ,(frontier (U ∩ f.representative ⁻¹'
        connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite) →
      (∀ x ∈ C \ K,
          let D := connectedComponentIn (C \ K) x
          IsCompact (frontier D) ∧
            (∀ v ∈ frontier D,∃ e : OpenPartialHomeomorph ℂ ℂ,v ∈ e.source ∧ e v = 0 ∧
              ∀ w ∈ e.source,w ∈ frontier D ↔ (e w).re = 0) ∧
            (∀ v : frontier D,∃ e : OpenPartialHomeomorph (frontier D) ℝ,v ∈ e.source) ∧
            ∃ b : Finset (Set ℂ),(⋃ C ∈ b,C) = frontier D ∧
              (∀ C ∈ b,TauCeti.IsJordanCurve C) ∧
              (∀ C ∈ b,∀ D' ∈ b,C ≠ D' → Disjoint C D')) →
      (∀ v : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,v ∈ e.source) →
      ∀ b : Finset (Set ℂ),(∀ B ∈ b,TauCeti.IsJordanCurve B) →
        (∀ B ∈ b,∀ D ∈ b,B ≠ D → Disjoint B D) → (⋃ B ∈ b,B) = frontier C →
      ∀ (T : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
        (∀ i,(⋃ B ∈ T i,B) = plane '' (closure C ∩ f.representative ⁻¹' A i)) →
        (⋃ B ∈ F,B) = plane '' K → (∀ B ∈ F,∃! i,B ∈ T i) →
        (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
          p ∈ plane '' frontier C ∧ q ∈ plane '' frontier C ∧ B \ {p,q} ⊆ plane '' C) →
        (∀ B ∈ F,∀ D ∈ F,B ≠ D → Disjoint B D) →
        (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
          p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),[Q.Finite] → Q.Connected →
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ → E(Q) = (F : Set (Set Plane)) →
        (∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (plane.symm '' B) ⊆ frontier S) →
      (∀ x (hx : x ∈ C \ K),∀ i,
          |(∫ y in connectedComponentIn (C \ K) x,(NoWanderingDomains.sphericalDeriv
              (FunctionTheory.meromorphicSphereValue f.representative) y)^2)/
              (∫⁻ y in connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x),σ y).toReal -
            (∑ B ∈ (T i).filter (fun B => Q.Inc B
              (connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C))),
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i))
                (f.representative '' (plane.symm '' B))).toReal /
              (MCWDClassification.affineSphericalTrace (ζ i) (d i) (Icc (-r i) (r i)) univ).toReal)| ≤
            H*(TauCeti.circleLIntegral ((frontier (connectedComponentIn (C \ K) x) ∩
              f.representative ⁻¹' (connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x))).indicator
              (U.indicator (fun y => ENNReal.ofReal (NoWanderingDomains.sphericalDeriv
                (FunctionTheory.meromorphicSphereValue f.representative) y)))) 0 R).toReal) := by
    intro R hR haR
    dsimp only
    intro hCritical hHits hPieces _hCcharts bC _hJC _hDisC _hCoverC T F hTi hF hLabels hProper hFPair hAxis
      Q _inst _hConn hQV _hQE hQInc x hx i
    obtain ⟨_hDk,_hDflat,_hDcharts,JD,hJDCover,hJD,hJDDis⟩ := hPieces x hx
    have hfx : f.representative x ∈ Ω \ ⋃ i,A i := by
      refine ⟨(connectedComponentIn_subset _ _ hx.1).1.2,?_⟩
      intro hf
      exact hx.2 ⟨subset_closure hx.1,hf⟩
    obtain ⟨t,htlim,htinside⟩ := hStep (r i) (hr i)
    rcases hCellCases (f.representative x) hfx with hCellL | hCellR
    · have hm := hMeanL f hn hz n hΩ hΩk hΩV s hJ hdis hfront hPoly havoidBoundary
        A p q hpoly harc hinterior hpair havoid hΩc hAΩ hends l u hl hu hne htraces hCellCases
        a hR hCritical hHits x hx JD hJD hJDDis hJDCover.symm
        T F hTi hF (fun B hB => (hLabels B hB).exists) hProper hFPair hAxis Q hQV hQInc hCellL
      obtain ⟨ν,_hν,_hν0,hShift,_hTrace,_hNorm⟩ := hshift i l (by simp)
      have hBase : ∀ s₀ ∈ Icc (-r i) (r i),ζ i+s₀ • d i ∈ A i ∩ frontier cellL :=
        fun s₀ hs => ⟨(hbase i s₀ hs).1,(htraces i (hbase i s₀ hs).1).1⟩
      have he := hm i (ζ i) (d i) ν (hd i) (r i) (hr i)
        (by simpa only [hCellL] using hBase) (by simpa only [hCellL] using hShift) t htlim htinside
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      simpa only [areas,alphas,betas,Bool.false_eq_true,ite_false,hCellL] using (hCoeff false i).2
    · have hm := hMeanR f hn hz n hΩ hΩk hΩV s hJ hdis hfront hPoly havoidBoundary
        A p q hpoly harc hinterior hpair havoid hΩc hAΩ hends l u hl hu hne htraces hCellCases
        a hR hCritical hHits x hx JD hJD hJDDis hJDCover.symm
        T F hTi hF (fun B hB => (hLabels B hB).exists) hProper hFPair hAxis Q hQV hQInc hCellR
      obtain ⟨ν,_hν,_hν0,hShift,_hTrace,_hNorm⟩ := hshift i u (by simp)
      have hBase : ∀ s₀ ∈ Icc (-r i) (r i),ζ i+s₀ • d i ∈ A i ∩ frontier cellR :=
        fun s₀ hs => ⟨(hbase i s₀ hs).1,(htraces i (hbase i s₀ hs).1).2⟩
      have he := hm i (ζ i) (d i) ν (hd i) (r i) (hr i)
        (by simpa only [hCellR] using hBase) (by simpa only [hCellR] using hShift) t htlim htinside
      apply he.trans
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      simpa [areas,alphas,betas,hCellR] using (hCoeff true i).2
  obtain ⟨N,hN,_h0,hPrincipal⟩ := f.forwardComponent_all_good_radii_principal_of_uniform_native_means
    hn hz n hΩ hΩc hΩk hΩV s hJ hdis hfront hPoly havoidBoundary A p q hAΩ hpoly harc
    hinterior hends hpair havoid l u hl hu hne htraces hCells a ha hreg hSourceFinite
    ζ d r hd hr hq H hH.le hLocal
  refine ⟨(∫⁻ y in Ω,σ y).toReal*
    (4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*H,N,hN,?_⟩
  intro R hR hRN haR
  simpa only [mul_assoc] using hPrincipal R hR hRN haR
end WanderingDynamics.PlaneMeromorphicMap
