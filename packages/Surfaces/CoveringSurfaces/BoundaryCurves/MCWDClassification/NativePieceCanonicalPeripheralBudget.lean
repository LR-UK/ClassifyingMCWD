module
public import MCWDClassification.NativePieceCanonicalSignedBankBudget
public import MCWDClassification.NativePieceWholePeripheralCertificate
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology BigOperators ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Canonical peripheral selection DERIVED on the SAME final native
signed-budget graph. Source-only bad values are inserted before G is
selected. The original relative H, all-G frame, measured lengths and
arbitrary-cutoff signed budget are unchanged. No peripheral selection,
absolute support or whole-edge incidence is a hypothesis. -/
theorem forwardComponent_native_piece_signed_budget_with_peripheral_selection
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
          ∃ HP : ℕ → Finset (Set S),
            (∀ k : ℕ,
              let W := Δ ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}
              W = {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} ∧
              frontier W ⊆ S ∧ HP k ⊆ G ∧ Disjoint (H (k+1)) (HP k) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier W) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ) ∧
              ((frontier W \ Δ) \ ((Subtype.val : S → ℂ) '' (V : Set S))) ⊆
                ⋃ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) ∧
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
  obtain ⟨EP,hEP,_hzero,hGlobal,hPeripheral⟩ :=
    f.forwardComponent_native_piece_whole_peripheral_certificate hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
      hAavoid a hR hcritical hfinite x hx J hJsource hdisSource hfrontSource
  obtain ⟨N,hN,EB,hEB,hNative⟩ := f.forwardComponent_native_piece_canonical_signed_bank_budget
    hn hz n hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
    hAavoid a hR hcritical hfinite x hx J hJsource hdisSource hfrontSource
  refine ⟨N,hN,EB ∪ EP,hEB.union hEP,?_⟩
  intro Z
  let Bad : Set S := (Subtype.val : S → ℂ) ⁻¹' EP
  have hBad : Bad.Finite := hEP.preimage (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨V,G,F,hFG,hZV,hEBV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,hBank⟩ := hNative (Z ∪ hBad.toFinset)
  have hZ : Z ⊆ V := Finset.Subset.trans Finset.subset_union_left hZV
  have hEPV (y : S) (hy : y.val ∈ EP) : y ∈ V :=
    hZV (Finset.mem_union_right Z (hBad.mem_toFinset.mpr hy))
  have hEV : (EB ∪ EP) ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) := by
    intro y hy
    rcases hy.1 with h | h
    · exact hEBV ⟨h,hy.2⟩
    · exact ⟨⟨y,hy.2⟩,hEPV ⟨y,hy.2⟩ h,rfl⟩
  have hconn (B : Set S) (hB : B ∈ G) : IsPreconnected (B \ (V : Set S)) :=
    (hGtopo B hB).2.2.2.1
  have hne (B : Set S) (hB : B ∈ G) :
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))).Nonempty := by
    let g : G := ⟨B,hB⟩
    have hc := hFrame g
    obtain ⟨t,hat,htb⟩ := exists_between hc.lower_lt_upper
    refine ⟨((frame g).param t : ℂ),(frame g).param t,?_,rfl⟩
    rw [hc.open_carrier]
    exact ⟨t,⟨hat,htb⟩,rfl⟩
  have hclass (B : Set S) (hB : B ∈ G) :
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Δ ∨
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ := by
    rcases hGclass B hB with h | h
    · left
      rintro y ⟨p,hp,rfl⟩
      exact h hp
    · right
      rintro y ⟨p,hp,rfl⟩
      exact h hp
  have hHR (k : ℕ) : ∀ B ∈ H (k+1),
      ((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ Δ := by
    intro B hB y hy
    exact ((hH (k+1)).2.2 B hB hy).2
  have hSelect (k : ℕ) := hPeripheral V G hEPV hGcover hconn hne hclass k (H (k+1)) (hHR k)
  choose HP hHPG hRP hHPfront hHPdelta hHPcover using hSelect
  exact ⟨V,G,F,hFG,hZ,hEV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,HP,
    (fun k => ⟨(hGlobal k).1,(hGlobal k).2,hHPG k,hRP k,hHPfront k,hHPdelta k,hHPcover k⟩),hBank⟩
end WanderingDynamics.PlaneMeromorphicMap
