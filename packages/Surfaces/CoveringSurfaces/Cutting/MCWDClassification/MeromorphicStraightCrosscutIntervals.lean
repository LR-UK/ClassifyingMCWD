module
public import MCWDClassification.MeromorphicCutSegmentNoCycles
@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Function Schoenflies unitInterval
open scoped Topology Graph
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap

/-- For an actual noncritical STRAIGHT target crosscut, the constructed
finite component family contains only genuine intervals/arcs. Jordan cycles
are EXCLUDED by the compact real-target coordinate obstruction. The SAME
K/E/V/F/G/d, degree data, incidence and literal unit parameters are retained;
every original graph component is now a nontrivial full path. No no-cycle,
arc decomposition, source valence or dual/Euler conclusion is a premise. -/
theorem forwardComponent_straight_arc_topological_interval_components
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B) (a : ℂ)
    (A P : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (hP : P.Finite)
    (hinterior : A \ P ⊆ Ω)
    (harcs : ∀ y ∈ A \ P,FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (hPfront : A ∩ P ⊆ frontier Ω)
    (hstraight : ∀ y ∈ A ∩ P,∃ b : ℂ,y ≠ b ∧
      ∀ᶠ w in 𝓝 y,w ∈ A ↔ w ∈ segment ℝ y b)
    {α β : ℂ} (hαβ : α ≠ β) (hAseg : A ⊆ segment ℝ α β) :
    ∃ N : Set ℝ,volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R,0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        let H := EremenkosConjecture.complexPlaneHomeomorph
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K,p ∉ E → p ∈ C ∧ FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p : K,(p : ℂ) ∉ E → ∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∧
        (∀ p : K,(p : ℂ) ∈ E → ∃ e : OpenPartialHomeomorph K NNReal,
          p ∈ e.source ∧ e p = 0) ∧
        (∀ p : K,(∃ e : OpenPartialHomeomorph K ℝ,p ∈ e.source) ∨
          (∃ e : OpenPartialHomeomorph K NNReal,p ∈ e.source ∧ e p = 0)) ∧
        ∃ (V : Finset K) (F : Finset (Set K))
          (G : Graph Plane (Set K)) (d : Set K → ℝ → Plane),
          E ⊆ (Subtype.val : K → ℂ) '' (V : Set K) ∧ (⋃ B ∈ F,B) = univ ∧
          G.Finite ∧ G.IsDrawing d ∧ Graph.pointSet G d = H '' K ∧
          V(G) = H '' ((Subtype.val : K → ℂ) '' (V : Set K)) ∧ E(G) = (F : Set (Set K)) ∧
          (∀ B x,G.Inc B x ↔ B ∈ F ∧ (x = d B 0 ∨ x = d B 1)) ∧
          (∀ p ∈ E,H p ∈ V(G)) ∧
          (∀ B x,¬ G.IsLoopAt B x) ∧
          (∀ p ∈ V,G.degree (H (p : ℂ)) = if (p : ℂ) ∈ E then 1 else 2) ∧
          (∀ x ∈ V(G),G.degree x = 1 ∨ G.degree x = 2) ∧
          (∀ x ∈ V(G),0 < G.degree x ∧ G.degree x ≤ 2) ∧
          (∀ u ∈ V(G),let J := G.induce (G.component u)
            J.Finite ∧ J.Connected ∧ J.IsDrawing d ∧
            (∀ x ∈ V(J),J.degree x = G.degree x) ∧
            (∃ p q L,p ≠ q ∧ J.IsPathGraph p L q)) ∧
          (∃ T : Finset (Set Plane),(⋃ B ∈ T,B) = H '' K ∧
            (∀ B ∈ T,∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween B p q) ∧
            (∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) ∧
            (∀ B ∈ T,∀ x ∈ B,connectedComponentIn (H '' K) x = B) ∧
            ∀ u ∈ V(G),∀ x ∈ Graph.pointSet (G.induce (G.component u)) d,
              connectedComponentIn (H '' K) x = Graph.pointSet (G.induce (G.component u)) d) ∧
          (∀ B ∈ F,d B '' I = H '' ((Subtype.val : K → ℂ) '' B) ∧
            d B '' Ioo 0 1 = H '' ((Subtype.val : K → ℂ) '' (B \ (V : Set K)))) ∧
          ∀ B ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
            B = δ '' Icc 0 1 ∧ B \ (V : Set K) = δ '' Ioo 0 1 ∧
            (∀ t,d B t = H (δ t : ℂ)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V := by
  obtain ⟨N,hN,hzero,hgeometry⟩ :=
    f.forwardComponent_fixed_arc_topological_arc_jordan_components hn hz n hΩ hΩc hΩk hΩV
      s hJ hdis hfront a A P hA hAΩ hP hinterior harcs havoid hPfront hstraight
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨hK,hE,hEK,hregular,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,hfin,hdraw,hpoint,
    hV,hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,hcomponents,hfamily,himages,hparams⟩ :=
    hgeometry R hR hRN
  let : G.Finite := hfin
  have hnoComplex := f.forwardComponent_cut_straight_arc_no_jordan_subsets
    hn hz n Ω hΩk hΩV a R A hαβ hAseg havoid
  have hnoPlane (B : Set Plane) (hBK : B ⊆ H '' K) : ¬ Schoenflies.IsJordanCurve B := by
    intro hB
    have hpre : H.symm '' B ⊆ K := by
      rintro p ⟨x,hx,rfl⟩
      obtain ⟨w,hw,hwx⟩ := hBK hx
      rw [←hwx,H.symm_apply_apply]
      exact hw
    have hj : TauCeti.IsJordanCurve (H.symm '' B) :=
      (TauCeti.isJordanCurve_image_homeomorph_iff H.symm).mpr
        (EremenkosConjecture.tauCeti_isJordanCurve_of_schoenflies hB)
    exact hnoComplex _ hpre hj
  have hpaths : ∀ u ∈ V(G),let J := G.induce (G.component u)
      J.Finite ∧ J.Connected ∧ J.IsDrawing d ∧
      (∀ x ∈ V(J),J.degree x = G.degree x) ∧
      (∃ p q L,p ≠ q ∧ J.IsPathGraph p L q) := by
    intro u hu
    obtain ⟨hJf,hJc,hJd,hJdeg,hclass⟩ := hcomponents u hu
    refine ⟨hJf,hJc,hJd,hJdeg,?_⟩
    rcases hclass with hp | ⟨e,p,q,D,_,hcycle,hverts,hedges⟩
    · exact hp
    · have hsub : Graph.pointSet (G.induce (G.component u)) d ⊆ H '' K := by
        intro x hx
        rw [←hpoint,Graph.pointSet_eq_iUnion_component G d]
        exact mem_iUnion₂.mpr ⟨u,hu,hx⟩
      exact (hnoPlane _ hsub
        (hJd.isJordanCurve_pointSet_of_exhaustive_cycle hcycle hverts hedges)).elim
  obtain ⟨T,hTcover,hTgeom,hTpair,hTcomponents,hTgraph⟩ := hfamily
  have hTarc : ∀ B ∈ T,∃ p q,p ≠ q ∧ Schoenflies.IsArcBetween B p q := by
    intro B hB
    apply (hTgeom B hB).resolve_right
    apply hnoPlane
    intro x hx
    rw [←hTcover]
    exact mem_iUnion₂.mpr ⟨B,hB,hx⟩
  exact ⟨hK,hE,hEK,hregular,hreal,hhalf,hcharts,V,F,G,d,hEV,hcover,hfin,hdraw,hpoint,
    hV,hF,hInc,hmarked,hloop,hdegrees,hvalues,hbounds,hpaths,
    ⟨T,hTcover,hTarc,hTpair,hTcomponents,hTgraph⟩,himages,hparams⟩

end WanderingDynamics.PlaneMeromorphicMap
