module
public import MCWDClassification.TargetLineSameLayerLengthFullAxes
public import MCWDClassification.PolygonalNetworkCellAnalyticFrontiers
public import MCWDClassification.NetworkPieceCellComponentIdentity
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory
open scoped Topology BigOperators ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Retains rich ORIGINAL closed-edge axis witnesses for ALL G, including peripheral edges.
 SAME-native-piece physical subdivision carrying the ORIGINAL circle
length and every canonical-layer relative frontier simultaneously. The
actual target cell is NOT assumed polygonal. Target extending lines and
corner germs are derived from the original polygons/cuts; source Jordan
data are the existing good-radius certificate. No edge count, metric or
layer-frontier identity is supplied. -/
theorem forwardComponent_native_piece_same_layer_frontiers_length_full_axes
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
      let W := U ∩ f.representative ⁻¹' Δ
      let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier D ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let ρ := U.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
    ∃ E₁ : Set ℂ,E₁.Finite ∧ ∀ Z : Finset S,∃ (V : Finset S) (G F : Finset (Set S)),
      Z ⊆ V ∧ (E ∪ E₁) ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) ∧ F ⊆ G ∧
      (⋃ A ∈ G,A) = univ ∧
      (∀ A ∈ G,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set S)) ∧
        IsPreconnected (A \ (V : Set S)) ∧ closure (A \ (V : Set S)) = A ∧
        Disjoint (A \ (V : Set S)) (V : Set S) ∧ frontier (A \ (V : Set S)) ⊆ (V : Set S) ∧
        ∃ (δ : ℝ → S) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set S) = δ '' Ioo a b ∧
          frontier (A \ (V : Set S)) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V ∧
          ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc a b) ∧
            (∀ t ∈ Icc a b,deriv β t ≠ 0) ∧ (∀ t ∈ Icc a b,β t = (δ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            (∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
            ∃ γ : Path (δ a : ℂ) (δ b : ℂ),
              (∀ t : I,γ t = (δ (a+(b-a)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
              range γ = (fun t => (δ t : ℂ)) '' Icc a b ∧
              γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo a b ∧
              eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
                ∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2))) ∧
      (∀ A ∈ G,∀ B ∈ G,A ≠ B → Disjoint (A \ (V : Set S)) (B \ (V : Set S)) ∧
        A ∩ B ⊆ (V : Set S)) ∧
      (∀ A ∈ G,∀ y ∈ A \ (V : Set S),y.val ∉ E ∧ FunctionTheory.HasRegularAnalyticArcAt S y.val) ∧
      (∀ A ∈ G,(A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∨
        (A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Δ)) ∧
      (∀ A ∈ F,A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Δ) \ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      ∃ (p q : F → ℝ) (β : F → ℝ → ℂ) (m : F → ℕ) (L : F → ℝ),
        (∀ j : F,∃ (δ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ)
          (γ : Path (δ (p j) : ℂ) (δ (q j) : ℂ)),
          p j < q j ∧ ContinuousOn δ (Icc (p j) (q j)) ∧ InjOn δ (Icc (p j) (q j)) ∧
          j.val = δ '' Icc (p j) (q j) ∧ j.val \ (V : Set S) = δ '' Ioo (p j) (q j) ∧
          frontier (j.val \ (V : Set S)) = {δ (p j),δ (q j)} ∧
          δ (p j) ≠ δ (q j) ∧ δ (p j) ∈ V ∧ δ (q j) ∈ V ∧
          AnalyticOnNhd ℝ (β j) (Icc (p j) (q j)) ∧
          (∀ t ∈ Icc (p j) (q j),deriv (β j) t ≠ 0) ∧
          (∀ t ∈ Icc (p j) (q j),β j t = (δ t : ℂ)) ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
          (∀ t ∈ Icc (p j) (q j),(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
          (∀ t : ℝ,β j t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
          (∀ t : I,γ t = (δ (p j+(q j-p j)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
          range γ = (fun t => (δ t : ℂ)) '' Icc (p j) (q j) ∧
          γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo (p j) (q j) ∧
          0 ≤ L j ∧ ENNReal.ofReal (L j) =
            ∫⁻ t in Ioo (p j) (q j),ENNReal.ofReal (2*‖deriv (β j) t‖/(1+‖β j t‖^2)) ∧
          eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j) ∧
          ∀ y ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)),
            (frontier D ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞) ∧
            {u ∈ frontier D ∩ W | f.representative u = y}.encard = (m j : ℕ∞) ∧
            {u ∈ circleMap 0 R '' Θ | f.representative u = y}.encard = (m j : ℕ∞)) ∧
        (∀ j : F,1 ≤ m j) ∧
        (∑ j : F,ENNReal.ofReal (L j)) ≤ TauCeti.circleLIntegral ((frontier D ∩ W).indicator ρ) 0 R ∧
        TauCeti.circleLIntegral ((frontier D ∩ W).indicator ρ) 0 R < ∞ ∧
        (TauCeti.circleLIntegral ((frontier D ∩ W).indicator ρ) 0 R =
          ∑ j : F,(m j : ℝ≥0∞) * ENNReal.ofReal (L j)) ∧
        ∀ level : ℕ,∃ H : Finset (Set S),H ⊆ G ∧
          (frontier (Δ ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D x}) ∩ Δ) \
            ((Subtype.val : S → ℂ) '' (V : Set S)) =
              ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ∧
          ∀ A ∈ H,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆
            frontier (Δ ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D x}) ∩ Δ := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  have hAc (i : ι) : IsClosed (A i) := by
    have heq : H.symm '' (H '' A i) = A i := H.symm_image_image _
    exact (heq ▸ ((harc i).isArc.isCompact.image H.symm.continuous)).isClosed
  have hK : IsClosed (⋃ i,A i) := isClosed_iUnion_of_finite hAc
  have hΔ : IsOpen Δ := (hΩ.sdiff hK).connectedComponentIn
  have hsub : Δ ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔk : IsCompact (closure Δ) :=
    hΩk.of_isClosed_subset isClosed_closure (closure_mono hsub)
  have hΔV : closure Δ ⊆ f.forwardComponent z (n+1) := (closure_mono hsub).trans hΩV
  have hΔavoid : Disjoint (frontier Δ)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)) := by
    apply disjoint_left.mpr
    intro v hv hcv
    rcases MCWDClassification.cut_cell_frontier_subset_original_network hΩ hK
      (f.representative x) hv with hv | hv
    · exact disjoint_left.mp havoid hv hcv
    · obtain ⟨i,hvi⟩ := mem_iUnion.mp hv
      exact disjoint_left.mp (hAavoid i) hvi hcv
  obtain ⟨L,hcover,hreg⟩ := MCWDClassification.polygonal_network_cells_extending_analytic_lines
    hΩ s hfront hcircle A p q hpoly harc
  have hid := f.forwardComponent_radial_network_piece_eq_cell_radial_component
    hn hz n Ω hΩk hΩV a R (⋃ i,A i) x hx
  obtain ⟨P,hP,_hends,hArcs⟩ := MCWDClassification.polygonal_network_cells_finite_analytic_frontiers
    hΩ s hJ hdis hfront hcircle A p q hpoly harc hinterior hpair
  have hUreg : (f.forwardComponent z n : Set ℂ) ⊆ f.regularSet := by
    intro v hv
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hv) 0
  have hSpull : ∀ v ∈ (f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' (frontier Δ \ P),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Δ \ P)) v := by
    intro v hv
    have hd : deriv f.representative v ≠ 0 := by
      intro hzero
      exact disjoint_left.mp hΔavoid hv.2.1 ⟨v,⟨hv.1,hzero⟩,rfl⟩
    exact MCWDClassification.hasRegularAnalyticArcAt_restricted_preimage_noncritical
      (f.forwardComponent z n).isOpen (f.analyticOnNhd_regularSet.mono hUreg) hv.1 hd
      (hArcs (f.representative x) (f.representative v) hv.2.1 hv.2.2).2
  have hxUΩ : x ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω :=
    (connectedComponentIn_subset _ _ hx.1).1
  have hxCell : x ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ := by
    refine ⟨hxUΩ.1,mem_connectedComponentIn ⟨hxUΩ.2,?_⟩⟩
    intro h
    exact hx.2 ⟨subset_closure hx.1,h⟩
  have hxR : ‖x‖ < R := by
    simpa only [mem_ball,dist_zero_right] using (connectedComponentIn_subset _ _ hx.1).2
  have hfrontCell : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ) ∩ ball (0 : ℂ) R) x) = ⋃ B ∈ J,B := by
    rw [←hid]
    exact hfrontSource
  have hΔc : IsConnected Δ := isConnected_connectedComponentIn_iff.mpr
    ⟨hxUΩ.2,fun h => hx.2 ⟨subset_closure hx.1,h⟩⟩
  have hh := f.forwardComponent_same_physical_edges_layer_frontiers_and_length_full_axes
    hn hz n hΔ hΔc hΔk hΔV L (hcover (f.representative x)) hreg P hP hSpull hΔavoid
    x R hR hcritical (hfinite (f.representative x)) hxCell hxR J hJsource hdisSource hfrontCell
  let Ψ : Set ℂ → Prop := fun Carrier =>
    let S := f.representative '' frontier Carrier
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier Carrier ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let ρ := ((f.forwardComponent z n : Set ℂ)).indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative Carrier y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ f.representative (circleMap 0 R Real.pi) ∈ E ∧
    ∃ E₁ : Set ℂ,E₁.Finite ∧ ∀ Z : Finset S,∃ (V : Finset S) (G F : Finset (Set S)),
      Z ⊆ V ∧ (E ∪ E₁) ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) ∧ F ⊆ G ∧
      (⋃ A ∈ G,A) = univ ∧
      (∀ A ∈ G,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set S)) ∧
        IsPreconnected (A \ (V : Set S)) ∧ closure (A \ (V : Set S)) = A ∧
        Disjoint (A \ (V : Set S)) (V : Set S) ∧ frontier (A \ (V : Set S)) ⊆ (V : Set S) ∧
        ∃ (δ : ℝ → S) (a b : ℝ),a < b ∧ ContinuousOn δ (Icc a b) ∧ InjOn δ (Icc a b) ∧
          A = δ '' Icc a b ∧ A \ (V : Set S) = δ '' Ioo a b ∧
          frontier (A \ (V : Set S)) = {δ a,δ b} ∧
          δ a ≠ δ b ∧ δ a ∈ V ∧ δ b ∈ V ∧
          ∃ β : ℝ → ℂ,AnalyticOnNhd ℝ β (Icc a b) ∧
            (∀ t ∈ Icc a b,deriv β t ≠ 0) ∧ (∀ t ∈ Icc a b,β t = (δ t : ℂ)) ∧
          ∃ (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ),
            AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
            (∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
            (∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
            ∃ γ : Path (δ a : ℂ) (δ b : ℂ),
              (∀ t : I,γ t = (δ (a+(b-a)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
              range γ = (fun t => (δ t : ℂ)) '' Icc a b ∧
              γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo a b ∧
              eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
                ∫⁻ t in Ioo a b,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2))) ∧
      (∀ A ∈ G,∀ B ∈ G,A ≠ B → Disjoint (A \ (V : Set S)) (B \ (V : Set S)) ∧
        A ∩ B ⊆ (V : Set S)) ∧
      (∀ A ∈ G,∀ y ∈ A \ (V : Set S),y.val ∉ E ∧ FunctionTheory.HasRegularAnalyticArcAt S y.val) ∧
      (∀ A ∈ G,(A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∨
        (A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Δ)) ∧
      (∀ A ∈ F,A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Δ) \ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      ∃ (p q : F → ℝ) (β : F → ℝ → ℂ) (m : F → ℕ) (L : F → ℝ),
        (∀ j : F,∃ (δ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ)
          (γ : Path (δ (p j) : ℂ) (δ (q j) : ℂ)),
          p j < q j ∧ ContinuousOn δ (Icc (p j) (q j)) ∧ InjOn δ (Icc (p j) (q j)) ∧
          j.val = δ '' Icc (p j) (q j) ∧ j.val \ (V : Set S) = δ '' Ioo (p j) (q j) ∧
          frontier (j.val \ (V : Set S)) = {δ (p j),δ (q j)} ∧
          δ (p j) ≠ δ (q j) ∧ δ (p j) ∈ V ∧ δ (q j) ∈ V ∧
          AnalyticOnNhd ℝ (β j) (Icc (p j) (q j)) ∧
          (∀ t ∈ Icc (p j) (q j),deriv (β j) t ≠ 0) ∧
          (∀ t ∈ Icc (p j) (q j),β j t = (δ t : ℂ)) ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
          (∀ t ∈ Icc (p j) (q j),(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
          (∀ t : ℝ,β j t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
          (∀ t : I,γ t = (δ (p j+(q j-p j)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
          range γ = (fun t => (δ t : ℂ)) '' Icc (p j) (q j) ∧
          γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo (p j) (q j) ∧
          0 ≤ L j ∧ ENNReal.ofReal (L j) =
            ∫⁻ t in Ioo (p j) (q j),ENNReal.ofReal (2*‖deriv (β j) t‖/(1+‖β j t‖^2)) ∧
          eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j) ∧
          ∀ y ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)),
            (frontier Carrier ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞) ∧
            {u ∈ frontier Carrier ∩ W | f.representative u = y}.encard = (m j : ℕ∞) ∧
            {u ∈ circleMap 0 R '' Θ | f.representative u = y}.encard = (m j : ℕ∞)) ∧
        (∀ j : F,1 ≤ m j) ∧
        (∑ j : F,ENNReal.ofReal (L j)) ≤ TauCeti.circleLIntegral ((frontier Carrier ∩ W).indicator ρ) 0 R ∧
        TauCeti.circleLIntegral ((frontier Carrier ∩ W).indicator ρ) 0 R < ∞ ∧
        (TauCeti.circleLIntegral ((frontier Carrier ∩ W).indicator ρ) 0 R =
          ∑ j : F,(m j : ℝ≥0∞) * ENNReal.ofReal (L j)) ∧
        ∀ level : ℕ,∃ H : Finset (Set S),H ⊆ G ∧
          (frontier (Δ ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative Carrier x}) ∩ Δ) \
            ((Subtype.val : S → ℂ) '' (V : Set S)) =
              ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ∧
          ∀ A ∈ H,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆
            frontier (Δ ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative Carrier x}) ∩ Δ
  change Ψ _
  have hh' : Ψ (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Δ) ∩ ball (0 : ℂ) R) x) := hh
  exact (congrArg Ψ hid.symm).mp hh'
end WanderingDynamics.PlaneMeromorphicMap
