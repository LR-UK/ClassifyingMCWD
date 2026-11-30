module
public import MCWDClassification.NativePieceSameLayerLengthFullAxes
public import MCWDClassification.MeromorphicNativePiecePhysicalImage
public import MCWDClassification.MeromorphicNetworkPieceTraceData
public import MCWDClassification.PhysicalFiniteSignedBankBudget
public import MCWDClassification.RetainedPhysicalAxisGerm
public import MCWDClassification.PhysicalAxisFrame
public import MCWDClassification.SubfamilyWitnessExtension
public import MCWDClassification.CanonicalLayerCutoffTransport
public import MCWDClassification.PolygonalNetworkCellAnalyticFrontiers
public import MCWDClassification.NetworkPieceCellComponentIdentity
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology BigOperators ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The ACTUAL native canonical signed-bank budget on the SAME original
radial source piece and radius. Bad values are selected BEFORE the graph
and retained as vertices. ONE all-edge frame literally extends measured
relative-edge frames. Full branch counts, central-frontier exclusions and
all charge sums are derived. Only ordinary original rectangle placement
and actual occupied bank samples remain inputs for the joined curves. -/
theorem forwardComponent_native_piece_canonical_signed_bank_budget
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A))
    (hAavoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) {R : ℝ} (hR : 0 < R)
    (hcritical : ∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0)
    (hfinite : ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite)
    (x : ℂ) (hx : x ∈ (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i)))
    (J : Finset (Set ℂ)) (hJsource : ∀ B ∈ J,TauCeti.IsJordanCurve B)
    (hdisSource : ∀ B ∈ J,∀ B' ∈ J,B ≠ B' → Disjoint B B')
    (hfrontSource : frontier (connectedComponentIn ((connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i))) x) = ⋃ B ∈ J,B) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let D := connectedComponentIn (C \ K) x
    let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
    let S := f.representative '' frontier D
    let ρ := U.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
    let freeLength := TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ ∀ Z : Finset S,
    ∃ (V : Finset S) (G F : Finset (Set S)) (hFG : F ⊆ G),
      let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
      Z ⊆ V ∧ E ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      (⋃ B ∈ G,B) = univ ∧
      (∀ B ∈ G,IsCompact B ∧ IsClosed B ∧ IsOpen (B \ (V : Set S)) ∧
        IsPreconnected (B \ (V : Set S)) ∧ closure (B \ (V : Set S)) = B ∧
        Disjoint (B \ (V : Set S)) (V : Set S) ∧ frontier (B \ (V : Set S)) ⊆ (V : Set S)) ∧
      (∀ B ∈ G,∀ B' ∈ G,B ≠ B' → Disjoint (B \ (V : Set S)) (B' \ (V : Set S)) ∧
        B ∩ B' ⊆ (V : Set S)) ∧
      (∀ B ∈ G,∀ y ∈ B \ (V : Set S),FunctionTheory.HasRegularAnalyticArcAt S y.val) ∧
      (∀ B ∈ G,(B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∨
        (B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Δ)) ∧
      (∀ B ∈ F,B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Δ) \ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      ∃ frame : G → PhysicalAxisFrame S,(∀ i, (frame i).Certifies i.val V) ∧
      ∃ (m : F → ℕ) (L : F → ℝ),
        (∀ j,1 ≤ m j ∧ 0 ≤ L j ∧ ENNReal.ofReal (L j) = (frame (inc j)).length ∧
          ∀ y ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)),
            (frontier D ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞)) ∧
        freeLength < ∞ ∧ freeLength = ∑ j : F,(m j : ℝ≥0∞)*ENNReal.ofReal (L j) ∧
        ∃ H : ℕ → Finset (Set S),
          (∀ level,H level ⊆ F ∧
            (frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ) \
              ((Subtype.val : S → ℂ) '' (V : Set S)) =
                ⋃ B ∈ H level,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ∧
            ∀ B ∈ H level,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆
              frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ) ∧
          ∀ (u v : G → ℝ),
            (∀ i,(frame i).lower < u i ∧ u i ≤ v i ∧ v i < (frame i).upper) →
            ∀ η : ℝ,0 < η →
            (∀ j : F,∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc (u (inc j)) (v (inc j)),
              inverseAxisOffsetCoord (frame (inc j)).scale h t ∈ (frame (inc j)).axis.target) →
            (∀ j : F,∀ h : ℝ,0 < |h| → |h| ≤ η → ∀ t ∈ Icc (u (inc j)) (v (inc j)),
              inverseAxisBank (frame (inc j)).axis (frame (inc j)).scale h t ∉ S) →
            ∀ M : ℕ,∀ O : ℕ → Finset (F × Bool),
              (∀ k ∈ Finset.range M,∀ z ∈ O k,∃ h t : ℝ,
                0 < h ∧ h ≤ η ∧ t ∈ Icc (u (inc z.1)) (v (inc z.1)) ∧
                inverseAxisBank (frame (inc z.1)).axis (frame (inc z.1)).scale (if z.2 then h else -h) t ∈
                  Δ ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
              (∑ k ∈ Finset.range M,∑ z ∈ (O k).filter (fun z => z.1.val ∈ H (k+1)),ENNReal.ofReal (L z.1)) ≤ freeLength := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  let S := f.representative '' frontier D
  let W := U ∩ f.representative ⁻¹' Δ
  let ρ := U.indicator (fun v => ENNReal.ofReal
    (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
  let freeLength := TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R
  let P := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : P.symm '' (P '' A i) = A i := P.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image P.symm.continuous)).isClosed
  have hA : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  obtain ⟨DO,VO,hDO,hVO,hDc,hΔc,hDk,hDreg,hDU,_hmap⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
      (⋃ i,A i) hA x hx
  have hDo : IsOpen D := by simpa only [hDO] using DO.isOpen
  have hDconn : IsConnected D := by simpa only [hDO] using hDc
  have hDcompact : IsCompact (closure D) := by simpa only [hDO] using hDk
  have hDregular : closure D ⊆ f.regularSet := by simpa only [hDO] using hDreg
  have hDsource : closure D ⊆ U := by simpa only [hDO] using hDU
  have hΔo : IsOpen Δ := by simpa only [hVO] using VO.isOpen
  obtain ⟨T,E₀,_hT,hE₀,hTE,hsource,himage,_hrelimage⟩ :=
    f.forwardComponent_native_piece_physical_image_regular_off_finite hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
      hAavoid a hR hcritical hfinite x hx
  obtain ⟨N,hN,E,hE,hBudget⟩ := f.exists_physical_finite_signed_bank_budget
    hn D hDo hDconn hDcompact hDregular J hJsource hdisSource hfrontSource
    T E₀ hE₀ hTE hsource himage
  obtain ⟨_Nmetric,_hNmetric,Eplot,_hEplot,_hseam,E₁,_hE₁,hFactory⟩ :=
    f.forwardComponent_native_piece_same_layer_frontiers_length_full_axes hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
      hAavoid a hR hcritical hfinite x hx J hJsource hdisSource hfrontSource
  refine ⟨N,hN,E,hE,?_⟩
  intro Z
  let Bad : Set S := (Subtype.val : S → ℂ) ⁻¹' E
  have hBad : Bad.Finite := hE.preimage (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨V,G,F,hZV,_hPlotV,hFG,hGcover,hGcert,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    low,high,β,m,L,hprofiles,hmpos,_hUnweighted,hFinite,hLength,hLayer⟩ :=
      hFactory (Z ∪ hBad.toFinset)
  let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
  have hinc : Injective inc := by
    intro i j hij
    exact Subtype.ext (congrArg (fun g : G => g.val) hij)
  have hZ : Z ⊆ V := Finset.Subset.trans Finset.subset_union_left hZV
  have hBV (y : S) (hy : y.val ∈ E) : y ∈ V :=
    hZV (Finset.mem_union_right Z (hBad.mem_toFinset.mpr hy))
  have hEV : E ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) := by
    intro y hy
    exact ⟨⟨y,hy.2⟩,hBV ⟨y,hy.2⟩ hy.1,rfl⟩
  have hGtopo (B : Set S) (hB : B ∈ G) :
      IsCompact B ∧ IsClosed B ∧ IsOpen (B \ (V : Set S)) ∧
      IsPreconnected (B \ (V : Set S)) ∧ closure (B \ (V : Set S)) = B ∧
      Disjoint (B \ (V : Set S)) (V : Set S) ∧ frontier (B \ (V : Set S)) ⊆ (V : Set S) := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := hGcert B hB
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have hWhole (g : G) : ∃ fr : PhysicalAxisFrame S,fr.Certifies g.val V := by
    obtain ⟨_,_,_,_,_,_,_,δ,a,b,hab,hδc,hδi,hclosed,hopen,hfr,hne,haV,hbV,
      ambient,hβ,hβd,hsame,e,d,he,hei,hd,hdt,haxis,γ,hγ,hinj,hγclosed,hγopen,hvar⟩ := hGcert g.val g.property
    exact ⟨⟨δ,a,b,ambient,e,d,γ⟩,
      ⟨hab,hδc,hδi,hclosed,hopen,hfr,hne,haV,hbV,hβ,hβd,hsame,he,hei,hd,hdt,haxis,
        hγ,hinj,hγclosed,hγopen,hvar⟩⟩
  have hPreferred (j : F) : ∃ fr : PhysicalAxisFrame S,fr.Certifies j.val V ∧
      0 ≤ L j ∧ ENNReal.ofReal (L j) = fr.length ∧
      ∀ y ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)),
        (frontier D ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞) := by
    obtain ⟨δ,e,d,γ,hab,hδc,hδi,hclosed,hopen,hfr,hne,haV,hbV,hβ,hβd,hsame,
      he,hei,hd,hdt,haxis,hγ,hinj,hγclosed,hγopen,hLn,hLint,hvar,hcounts⟩ := hprofiles j
    exact ⟨⟨δ,low j,high j,β j,e,d,γ⟩,
      ⟨hab,hδc,hδi,hclosed,hopen,hfr,hne,haV,hbV,hβ,hβd,hsame,he,hei,hd,hdt,haxis,
        hγ,hinj,hγclosed,hγopen,hvar.trans_eq hLint⟩,hLn,hLint,fun y hy => (hcounts y hy).1⟩
  choose preferred hPref hLn hLpref hCounts using hPreferred
  obtain ⟨frame,hFrame,hMatch⟩ := exists_subfamily_witness_extension inc hinc
    (fun (g : G) (fr : PhysicalAxisFrame S) => fr.Certifies g.val V)
    preferred hPref hWhole
  have hLframe (j : F) : ENNReal.ofReal (L j) = (frame (inc j)).length := by
    rw [hMatch j]
    exact hLpref j
  choose H hHG hHcover hHfront using hLayer
  have hHF (level : ℕ) : H level ⊆ F := by
    intro B hBH
    let g : G := ⟨B,hHG level hBH⟩
    have hc := hFrame g
    obtain ⟨t,hat,htb⟩ := exists_between hc.lower_lt_upper
    let y : S := (frame g).param t
    have hyo : y ∈ B \ (V : Set S) := by
      rw [hc.open_carrier]
      exact ⟨t,⟨hat,htb⟩,rfl⟩
    have hyΔ : (y : ℂ) ∈ Δ := (hHfront level B hBH ⟨y,hyo,rfl⟩).2
    have hy : (y : ℂ) ∈ (S ∩ Δ) \ (Subtype.val : S → ℂ) '' (V : Set S) := by
      refine ⟨⟨y.property,hyΔ⟩,?_⟩
      rintro ⟨w,hw,hwy⟩
      have heq : w = y := Subtype.ext hwy
      exact hyo.2 (heq ▸ hw)
    rw [←hFcover] at hy
    obtain ⟨j,w,hw,hwy⟩ := mem_iUnion.mp hy
    have heq : w = y := Subtype.ext hwy
    have hyj : y ∈ j.val \ (V : Set S) := heq ▸ hw
    by_cases hBj : B = j.val
    · exact hBj ▸ j.property
    · exact False.elim (disjoint_left.mp
        (hGpair B (hHG level hBH) j.val (hFG j.property) hBj).1 hyo hyj)
  have hFree : frontier D ∩ W = frontier D ∩ f.representative ⁻¹' Δ := by
    ext y
    constructor
    · rintro ⟨hy,_hyU,hyΔ⟩
      exact ⟨hy,hyΔ⟩
    · rintro ⟨hy,hyΔ⟩
      exact ⟨hy,hDsource (frontier_subset_closure hy),hyΔ⟩
  have hLengthLiteral : freeLength = ∑ j : F,(m j : ℝ≥0∞)*ENNReal.ofReal (L j) := by
    change TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R = _
    rw [←hFree]
    exact hLength
  have hFiniteLiteral : freeLength < ∞ := by
    change TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R < ∞
    rw [←hFree]
    exact hFinite
  refine ⟨V,G,F,hFG,hZ,hEV,hGcover,hGtopo,hGpair,(fun B hB y hy => (hGreg B hB y hy).2),
    hGclass,hFrel,hFpair,hFcover,frame,hFrame,m,L,?_,hFiniteLiteral,hLengthLiteral,H,
    (fun level => ⟨hHF level,hHcover level,hHfront level⟩),?_⟩
  · intro j
    exact ⟨hmpos j,hLn j,hLframe j,hCounts j⟩
  · intro u v htrim η hη htarget hoff M O hOccupied
    let point : F → ℂ := fun j => ((frame (inc j)).param (u (inc j)) : ℂ)
    have hu (j : F) : u (inc j) ∈ Ioo (frame (inc j)).lower (frame (inc j)).upper :=
      ⟨(htrim (inc j)).1,(htrim (inc j)).2.1.trans_lt (htrim (inc j)).2.2⟩
    have hPointOpen (j : F) : (frame (inc j)).param (u (inc j)) ∈ j.val \ (V : Set S) := by
      rw [(hFrame (inc j)).open_carrier]
      exact ⟨u (inc j),hu j,rfl⟩
    have hPointS (j : F) : point j ∈ S := ((frame (inc j)).param _).property
    have hPointE (j : F) : point j ∉ E := by
      intro hpE
      exact (hPointOpen j).2 (hBV ((frame (inc j)).param _) hpE)
    have hPointΔ (j : F) : point j ∈ Δ := hFrel j.val j.property (hPointOpen j)
    have hcenter (j : F) : point j = inverseAxisBank (frame (inc j)).axis (frame (inc j)).scale 0 (u (inc j)) := by
      have hc := hFrame (inc j)
      have hh := (hc.ambient_param _ (Ioo_subset_Icc_self (hu j))).symm.trans (hc.ambient_axis _)
      simpa only [point,inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hh
    have hcentering (j : F) : ∃ c : OpenPartialHomeomorph ℂ ℂ,
        point j ∈ c.source ∧ c (point j) = 0 ∧
        c.source ⊆ (frame (inc j)).axis.source ∧
        (∀ w : ℂ,(c w).re = ((frame (inc j)).axis w).re) ∧
        ∀ w ∈ c.source,w ∈ S ↔ (c w).re = 0 := by
      have hc := hFrame (inc j)
      have hopen : IsOpen ((frame (inc j)).param '' Ioo (frame (inc j)).lower (frame (inc j)).upper) := by
        rw [←hc.open_carrier]
        exact (hGtopo j.val (hFG j.property)).2.2.1
      apply exists_retained_physical_centered_axis_chart S (frame (inc j)).param (frame (inc j)).axis
        (frame (inc j)).scale (frame (inc j)).lower (frame (inc j)).upper
        hc.scale_ne hopen hc.axis_target _ (hu j)
      intro t ht
      exact (hc.ambient_param t ht).symm.trans (hc.ambient_axis t)
    choose centered hpc hc0 _hcSource hRe hAxis using hcentering
    let Pcharge := fun (k : ℕ) (z : F × Bool) => z.1.val ∈ H (k+1) ∧
      ∃ h t : ℝ,0 < h ∧ h ≤ η ∧ t ∈ Icc (u (inc z.1)) (v (inc z.1)) ∧
        inverseAxisBank (frame (inc z.1)).axis (frame (inc z.1)).scale (if z.2 then h else -h) t ∈
          Δ ∩ {y | (k+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
    have hAbove : ∀ k,N ≤ k → ∀ z,¬ Pcharge k z := by
      rintro k hk z ⟨_hH,h,t,_hh,_hle,_ht,hbank⟩
      have hlt : (N : ℕ∞) < (k+1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hk
      exact (not_le_of_gt hlt) (hbank.2.trans (hN _))
    have hBaseBudget (selected : ℕ → Finset (F × Bool))
        (hSel : ∀ k ∈ Finset.range N,∀ z ∈ selected k,Pcharge k z) :
        (∑ k ∈ Finset.range N,∑ z ∈ selected k,ENNReal.ofReal (L z.1)) ≤ freeLength := by
      have hSelected : ∀ k ∈ Finset.range N,∀ z ∈ selected k,
          point z.1 ∈ frontier (Δ ∩ {y | (k+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}) ∧
          ∃ h t : ℝ,0 < h ∧ h ≤ η ∧ t ∈ Icc (u (inc z.1)) (v (inc z.1)) ∧
            inverseAxisBank (frame (inc z.1)).axis (frame (inc z.1)).scale (if z.2 then h else -h) t ∈
              Δ ∩ {y | (k+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y} := by
        intro k hk z hz
        obtain ⟨hzH,hOcc⟩ := hSel k hk z hz
        exact ⟨(hHfront (k+1) z.1.val hzH ⟨(frame (inc z.1)).param _,hPointOpen z.1,rfl⟩).1,hOcc⟩
      have hb := hBudget F point hPointS hPointE Δ hΔo hPointΔ
        (fun j => (frame (inc j)).axis) centered (fun j => (frame (inc j)).scale)
        (fun j => u (inc j)) (fun j => v (inc j)) (fun _ => η)
        hpc hc0 hAxis hRe (fun _ => hη) (fun j => (htrim (inc j)).2.1)
        hcenter htarget hoff (fun j => ENNReal.ofReal (L j)) selected hSelected
      refine hb.trans_eq ?_
      change (∑ j : F,((frontier D ∩ f.representative ⁻¹' {point j}).encard : ℝ≥0∞) *
        ENNReal.ofReal (L j)) = freeLength
      rw [hLengthLiteral]
      apply Finset.sum_congr rfl
      intro j _
      have hh := hCounts j (point j) ⟨(frame (inc j)).param _,hPointOpen j,rfl⟩
      simp only [hh,ENat.toENNReal_coe]
    apply finite_selected_budget_any_cutoff Pcharge N (fun z => ENNReal.ofReal (L z.1))
      freeLength hAbove hBaseBudget M (fun k => (O k).filter (fun z => z.1.val ∈ H (k+1)))
    intro k hk z hz
    obtain ⟨hzO,hzH⟩ := Finset.mem_filter.mp hz
    exact ⟨hzH,hOccupied k hk z hzO⟩
end WanderingDynamics.PlaneMeromorphicMap
