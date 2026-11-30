module
public import MCWDClassification.TargetLineFiniteEdgeLengthFullAxes
public import MCWDClassification.MeromorphicTargetLineLayerFrontier
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Retains rich ORIGINAL closed-edge axis witnesses for ALL G, including peripheral edges.
 Target-line version: no target PolygonalCircle premise.
 ONE physical finite subdivision simultaneously retains the exact ORIGINAL
circleL, full source-count weighted analytic edge lengths, and the exact
selected finite edge sets of EVERY canonical layer frontier. All original
vertices, paths, endpoints and prescribed points are preserved. The radius
is unchanged. This does not join slit banks into Jordan boundary curves. -/
theorem forwardComponent_same_physical_edges_layer_frontiers_and_length_full_axes
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L₀ : Finset (Set ℂ)) (hcover : frontier Ω ⊆ ⋃ B ∈ L₀,B)
    (hL₀ : ∀ B ∈ L₀,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P₀ : Set ℂ) (hP₀ : P₀.Finite)
    (harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩
        f.representative ⁻¹' (frontier Ω \ P₀),
      FunctionTheory.HasRegularAnalyticArcAt
        ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P₀)) p)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (a : ℂ) (R : ℝ) (hR : 0 < R)
    (hcritical : ∀ p ∈ (f.forwardComponent z n : Set ℂ),‖p‖ = R → deriv f.representative p ≠ 0)
    (hfinite : (frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩
      sphere (0 : ℂ) R).Finite)
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (haR : ‖a‖ < R) (J : Finset (Set ℂ))
    (hJ₀ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis₀ : ∀ A ∈ J,∀ B ∈ J,A ≠ B → Disjoint A B)
    (hfront₀ : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) = ⋃ A ∈ J,A) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let S := f.representative '' frontier C
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    let ρ := U.indicator (fun p => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) p))
    ∃ N : ℕ,(∀ y : ℂ,MCWDClassification.fibreMultiplicity f.representative C y ≤ (N : ℕ∞)) ∧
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
      (∀ A ∈ G,(A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω) ∨
        (A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Ω)) ∧
      (∀ A ∈ F,A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Ω) \ (Subtype.val : S → ℂ) '' (V : Set S) ∧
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
            (frontier C ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞) ∧
            {u ∈ frontier C ∩ W | f.representative u = y}.encard = (m j : ℕ∞) ∧
            {u ∈ circleMap 0 R '' Θ | f.representative u = y}.encard = (m j : ℕ∞)) ∧
        (∀ j : F,1 ≤ m j) ∧
        (∑ j : F,ENNReal.ofReal (L j)) ≤ TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R ∧
        TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R < ∞ ∧
        (TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
          ∑ j : F,(m j : ℝ≥0∞) * ENNReal.ofReal (L j)) ∧
        ∀ level : ℕ,∃ H : Finset (Set S),H ⊆ G ∧
          (frontier (Ω ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C x}) ∩ Ω) \
            ((Subtype.val : S → ℂ) '' (V : Set S)) =
              ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ∧
          ∀ A ∈ H,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆
            frontier (Ω ∩ {x | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative C x}) ∩ Ω := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := f.representative '' frontier C
  obtain ⟨E₁,hE₁,_hseam₁,hLayer⟩ :=
    f.forwardComponent_canonical_layer_finite_edge_frontier_of_target_lines hn hz n hΩ hΩk hΩV
      L₀ hcover hL₀ P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ₀ hdis₀ hfront₀
  obtain ⟨N,hN,E,hE,hseam,hFactory⟩ :=
    f.forwardComponent_relative_circleL_finite_analytic_edges_full_axes hn hz n hΩ hΩc hΩk hΩV
      L₀ hcover hL₀ P₀ hP₀ harcs havoid a R hR hcritical hfinite
        ha haR J hJ₀ hdis₀ hfront₀
  refine ⟨N,hN,E,hE,hseam,E₁,hE₁,?_⟩
  intro Z
  let ES : Set S := (Subtype.val : S → ℂ) ⁻¹' E₁
  have hES : ES.Finite := hE₁.preimage (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨V,G,F,hZV,hEV,hFG,hGcover,hGcert,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    p,q,β,m,L,hprofiles,hL⟩ := hFactory (Z ∪ hES.toFinset)
  have hZ : Z ⊆ V := Finset.Subset.trans Finset.subset_union_left hZV
  have hE₁V (y : S) (hy : y.val ∈ E₁) : y ∈ V :=
    hZV (Finset.mem_union_right Z (hES.mem_toFinset.mpr hy))
  have hEVboth : (E ∪ E₁) ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) := by
    intro y hy
    rcases hy.1 with h | h
    · exact hEV ⟨h,hy.2⟩
    · exact ⟨⟨y,hy.2⟩,hE₁V ⟨y,hy.2⟩ h,rfl⟩
  have hmpos (j : F) : 1 ≤ m j := by
    obtain ⟨δ,e,d,γ,hpq,hδc,hδi,hclosed,hopen,hfr,hne,hpV,hqV,hβ,hβd,hsame,
      he,hei,hd,hdt,haxis,hγ,hinj,hγclosed,hγopen,hLn,hLint,hvar,hcounts⟩ := hprofiles j
    obtain ⟨t,hpt,htq⟩ := exists_between hpq
    have hyedge : (δ t : ℂ) ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)) := by
      refine ⟨δ t,?_,rfl⟩
      rw [hopen]
      exact ⟨t,⟨hpt,htq⟩,rfl⟩
    obtain ⟨u,hu,huδ⟩ := (δ t).property
    have hone : (1 : ℕ∞) ≤ (frontier C ∩ f.representative ⁻¹' {(δ t : ℂ)}).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨u,hu,huδ⟩
    rw [(hcounts (δ t) hyedge).1] at hone
    exact_mod_cast hone
  have hsum : (∑ j : F,ENNReal.ofReal (L j)) ≤
      TauCeti.circleLIntegral ((frontier C ∩ W).indicator
        (U.indicator (fun u => ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) u)))) 0 R := by
    rw [hL]
    apply Finset.sum_le_sum
    intro j _
    have hh : (1 : ℝ≥0∞) ≤ (m j : ℝ≥0∞) := by exact_mod_cast hmpos j
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (show 0 ≤ ENNReal.ofReal (L j) from bot_le)
  have hfiniteL : TauCeti.circleLIntegral ((frontier C ∩ W).indicator
        (U.indicator (fun u => ENNReal.ofReal
          (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) u)))) 0 R < ∞ := by
    rw [hL]
    apply ENNReal.sum_lt_top.mpr
    intro j _
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  refine ⟨V,G,F,hZ,hEVboth,hFG,hGcover,hGcert,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    p,q,β,m,L,hprofiles,hmpos,hsum,hfiniteL,hL,?_⟩
  apply hLayer V G hE₁V hGcover (fun A hA => (hGcert A hA).2.2.2.1)
  intro A hA
  rcases hGclass A hA with h | h
  · exact Or.inl (by rintro y ⟨u,hu,rfl⟩;exact h hu)
  · exact Or.inr (by rintro y ⟨u,hu,rfl⟩;exact h hu)
end WanderingDynamics.PlaneMeromorphicMap
