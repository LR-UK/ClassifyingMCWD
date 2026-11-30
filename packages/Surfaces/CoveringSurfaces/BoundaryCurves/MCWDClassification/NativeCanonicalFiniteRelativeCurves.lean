module
public import MCWDClassification.NativePieceCanonicalPeripheralBudget
public import MCWDClassification.FinitePhysicalFrameRelativeCurveSequence
public import MCWDClassification.BothCellTargetRegularOpen
public import MCWDClassification.MeromorphicOpenWeightedLayers
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology BigOperators ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The actual two-cell target geometry and SAME native signed-budget
subdivision construct finite actual relative curves at EVERY requested
finite canonical cutoff, with ONE common radius/width. Original source-only
N/E, graph, frame, H/HP and arbitrary-cutoff signed budget are all retained.
No curve, nondegeneracy, incidence or final variation bound is assumed. -/
theorem forwardComponent_native_canonical_finite_relative_curves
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
    (hΩconnected : IsConnected Ω) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (hCells : ∀ y ∈ Ω \ ⋃ i,A i,
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) l ∨
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) u)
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
        ∃ (H : ℕ → Finset (Set S)) (hH : ∀ level,H level ⊆ F ∧
            (frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ) \
              ((Subtype.val : S → ℂ) '' (V : Set S)) =
                ⋃ B ∈ H level,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ∧
            ∀ B ∈ H level,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆
              frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ),
          ∃ HP : ℕ → Finset (Set S),
            (∀ k : ℕ,
              let W := Δ ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}
              W = {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} ∧
              frontier W ⊆ S ∧ HP k ⊆ G ∧ Disjoint (H (k+1)) (HP k) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier W) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ) ∧
              ((frontier W \ Δ) \ ((Subtype.val : S → ℂ) '' (V : Set S))) ⊆
                ⋃ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) ∧
          (∀ M : ℕ,
            let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
    let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
    ∃ Z : Fin M → Finset ℂ,
      (∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,∀ k : Fin M,
        let K := selectedAxisObstacle (Z k) ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k)) ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) ρ h
        let A := W k \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier (W k)) ∧ IsOpen A ∧ A ⊆ Δ ∧ closure A ∩ Δ ⊆ W k ∧
          (frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Δ)).Finite ∧
          (∀ p ∈ frontier A,p ∉ Δ → p ∈ closure ((frontier A ∩ frontier Δ) \ {p})) ∧
          ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier A ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
            ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
              (localCurve : ∀ C,Idx C → ActualRelativeCurve Δ),
              (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Δ) ∧
              (∀ C i,OriginalJordanRelativeCurveWitness C.val Δ (localCurve C i)) ∧
              ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Δ,
                (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                (⋃ z,(c z).relativeCarrier) = frontier A ∩ Δ ∧
                (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Δ (c z)) ∧
          (∀ M : ℕ,
            let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
            let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
            ∃ Z : Fin M → Finset ℂ,
              (∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
              ∃ (ρ η : ℕ → ℝ),(∀ n,0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n,0 < η n) ∧
              ∀ h : ℕ → ℝ,(∀ n,h n ∈ Ioc 0 (η n)) →
                let K := fun n (k : Fin M) => selectedAxisObstacle (Z k)
                  ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
                  ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (ρ n) (h n)
                let A := fun n k => W k \ K n k
                (∀ n (k : Fin M),
                IsCompact (K n k) ∧ (K n k) ⊆ cthickening (ρ n) (frontier (W k)) ∧ IsOpen (A n k) ∧ (A n k) ⊆ Δ ∧ closure (A n k) ∩ Δ ⊆ W k ∧
                  (frontier ((Subtype.val : frontier (A n k) → ℂ) ⁻¹' Δ)).Finite ∧
                  (∀ p ∈ frontier (A n k),p ∉ Δ → p ∈ closure ((frontier (A n k) ∩ frontier Δ) \ {p})) ∧
                  ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier (A n k) ∧
                    (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
                    (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
                    ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
                      (localCurve : ∀ C,Idx C → ActualRelativeCurve Δ),
                      (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Δ) ∧
                      (∀ C i,OriginalJordanRelativeCurveWitness C.val Δ (localCurve C i)) ∧
                      ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Δ,
                        (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                        (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                        (⋃ z,(c z).relativeCarrier) = frontier (A n k) ∩ Δ ∧
                        (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                        ∀ z,OriginalJordanRelativeCurveWitness z.1.val Δ (c z)) ∧
                ∀ k : Fin M,∀ Q : Set ℂ,IsCompact Q → Q ⊆ W k → ∀ᶠ n in atTop,Q ⊆ A n k
) ∧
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
  let P := EremenkosConjecture.complexPlaneHomeomorph
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : P.symm '' (P '' A i) = A i := P.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image P.symm.continuous)).isClosed
  have hA : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  obtain ⟨DO,VO,hDO,hVO,_hDc,_hΔc,hDk,hDreg,_hDU,hmap⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
      (⋃ i,A i) hA x hx
  have hDo : IsOpen D := by simpa only [hDO] using DO.isOpen
  have hDcompact : IsCompact (closure D) := by simpa only [hDO] using hDk
  have hDregular : closure D ⊆ f.regularSet := by simpa only [hDO] using hDreg
  have hΔo : IsOpen Δ := by simpa only [hVO] using VO.isOpen
  have hm : MapsTo f.representative D Δ := by simpa only [hDO,hVO] using hmap
  have hΔcompact : IsCompact (closure Δ) := hΩk.of_isClosed_subset isClosed_closure
    (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
  have hxD : x ∈ D := mem_connectedComponentIn hx
  have hfx := connectedComponentIn_subset (Ω \ ⋃ i,A i) (f.representative x) (hm hxD)
  have hΔreg : interior (closure Δ) = Δ := both_target_cells_regular_open
    hΩ hΩconnected hΩk s hJ hdis hfront hcircle A p q hAΩ hpoly harc hinterior hends hpair
    l u hl hu hne htraces hCells (f.representative x) hfx
  have hLayers := f.weighted_fibre_layers_on_compact_regular_source hn D hDo hDcompact hDregular
  obtain ⟨N,hN,E,hE,hNative⟩ :=
    f.forwardComponent_native_piece_signed_budget_with_peripheral_selection hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair
      hAavoid a hR hcritical hfinite x hx J hJsource hdisSource hfrontSource
  refine ⟨N,hN,E,hE,?_⟩
  intro Z
  obtain ⟨V,G,F,hFG,hZV,hEV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,HP,hHP,hBank⟩ := hNative Z
  refine ⟨V,G,F,hFG,hZV,hEV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,HP,hHP,?_,?_,hBank⟩
  · intro M
    let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
    have hW (k : Fin M) : IsOpen (W k) := hΔo.inter (hLayers.2.1 (k.val+1))
    exact finite_physical_frame_selected_inner_actual_relative_curves M W hW
      (fun _ => inter_subset_left) hΔo hΔreg hΔcompact (fun k => (hHP k.val).2.1)
      V G (fun k => H (k.val+1)) (fun k => HP k.val)
      (fun k => Finset.Subset.trans (hH (k.val+1)).1 hFG)
      (fun k => (hHP k.val).2.2.1) (fun k => (hHP k.val).2.2.2.1)
      (fun A hA B hB hne => (hGpair A hA B hB hne).2) hGcover frame hFrame
      (fun i => (hGtopo i.val i.property).2.2.1)
      (fun k => (hH (k.val+1)).2.1) (fun k => (hHP k.val).2.2.2.2.1)
      (fun k => (hHP k.val).2.2.2.2.2.1) (fun k => (hHP k.val).2.2.2.2.2.2)
  · intro M
    let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
    have hW (k : Fin M) : IsOpen (W k) := hΔo.inter (hLayers.2.1 (k.val+1))
    exact finite_physical_frame_actual_relative_curve_approximation_sequence M W hW
      (fun _ => inter_subset_left) hΔo hΔreg hΔcompact (fun k => (hHP k.val).2.1)
      V G (fun k => H (k.val+1)) (fun k => HP k.val)
      (fun k => Finset.Subset.trans (hH (k.val+1)).1 hFG)
      (fun k => (hHP k.val).2.2.1) (fun k => (hHP k.val).2.2.2.1)
      (fun A hA B hB hne => (hGpair A hA B hB hne).2) hGcover frame hFrame
      (fun i => (hGtopo i.val i.property).2.2.1)
      (fun k => (hH (k.val+1)).2.1) (fun k => (hHP k.val).2.2.2.2.1)
      (fun k => (hHP k.val).2.2.2.2.2.1) (fun k => (hHP k.val).2.2.2.2.2.2)
end WanderingDynamics.PlaneMeromorphicMap
