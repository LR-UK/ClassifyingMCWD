module
public import MCWDClassification.PhysicalRelativeOpenEdgePartition
public import MCWDClassification.PhysicalFiniteEdgeIntegralRegrouping
public import MCWDClassification.MeromorphicTargetLinePhysicalUnitEdges
public import MCWDClassification.AnalyticSphericalSpeedFinite
public import MCWDClassification.TargetLinePhysicalLengthPartition
public import MCWDClassification.MeromorphicTargetLineFibreConstancy
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Retains rich ORIGINAL closed-edge axis witnesses for ALL G, including peripheral edges.
 Target-line version: exact original-circle length with no target-cell PolygonalCircle.
 On ONE fixed actual good radius, derive the ORIGINAL relative circleL
as the finite sum of FULL source counts times actual ambient spherical edge
lengths. The same physical subdivision retains prescribed and derived
exception vertices, all actual unit paths, finite real lengths and exact
original angular-source fibres. No independently chosen R, constant-count,
parameter partition, variation bound or length identity is input. This
is not yet a canonical-layer two-bank length assertion. -/
theorem forwardComponent_relative_circleL_finite_analytic_edges_full_axes
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L₀ : Finset (Set ℂ)) (hcover : frontier Ω ⊆ ⋃ B ∈ L₀,B)
    (hL₀ : ∀ B ∈ L₀,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
    (P₀ : Set ℂ) (hP₀ : P₀.Finite)
    (harcs : ∀ p ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' (frontier Ω \ P₀),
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
    ∀ Z : Finset S,∃ (V : Finset S) (G F : Finset (Set S)),
      Z ⊆ V ∧ E ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) ∧ F ⊆ G ∧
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
        TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
          ∑ j : F,(m j : ℝ≥0∞) * ENNReal.ofReal (L j) := by
  classical
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let S := f.representative '' frontier C
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let ρ := U.indicator (fun u => ENNReal.ofReal
    (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) u))
  obtain ⟨N,hN,Ec,hEc,hseamc,_,_,_,_,hConst⟩ :=
    f.forwardComponent_physical_boundary_fibre_local_constancy_of_target_lines hn hz n hΩ hΩk hΩV
      L₀ hcover hL₀ P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ₀ hdis₀ hfront₀
  obtain ⟨_,_,Ep,hEp,_,e,ε,hprofile,Tidx,hTidx,D,hDm,hDs,hDd,hDc,_,_,_,_,_,_,_,hOriginal⟩ :=
    f.forwardComponent_countable_physical_target_length_partition_of_target_lines hn hz n hΩ hΩk hΩV
      L₀ hcover hL₀ P₀ hP₀ harcs havoid a ha hR haR hcritical hfinite J hJ₀ hdis₀ hfront₀
  let Q := (S ∩ Ω) \ Ep
  let := hTidx.to_subtype
  obtain ⟨Eg,hEg,hFactory⟩ := f.forwardComponent_radial_cut_physical_unit_edges_of_target_lines
    hn hz n hΩ hΩc hΩk hΩV L₀ hcover hL₀ P₀ hP₀ harcs havoid a R hR hcritical hfinite J hJ₀ hdis₀ hfront₀
  let E := Ec ∪ Ep ∪ Eg
  have hE : E.Finite := (hEc.union hEp).union hEg
  refine ⟨N,hN,E,hE,Or.inl (Or.inl hseamc),?_⟩
  intro Z
  let ES : Set S := (Subtype.val : S → ℂ) ⁻¹' E
  have hES : ES.Finite := hE.preimage (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨V,G,hZV,hGcover,hGcert,hGpair,hGreg,hGclass⟩ := hFactory (Z ∪ hES.toFinset)
  have hZ : Z ⊆ V := Finset.Subset.trans Finset.subset_union_left hZV
  have hEV (y : S) (hy : y.val ∈ E) : y ∈ (V : Set S) :=
    hZV (Finset.mem_union_right Z (hES.mem_toFinset.mpr hy))
  let VV := (Subtype.val : S → ℂ) '' (V : Set S)
  have hVV : VV.Finite := V.finite_toSet.image _
  have hEVc : E ∩ S ⊆ VV := fun y hy => ⟨⟨y,hy.2⟩,hEV ⟨y,hy.2⟩ hy.1,rfl⟩
  have havoidE (y : S) (hy : y ∉ (V : Set S)) : y.val ∉ E := fun h => hy (hEV y h)
  obtain ⟨F,hFG,hFrel,hFpair,hFcover⟩ := MCWDClassification.finite_physical_relative_open_edge_partition
    hΩ V G hGcover (fun A hA B hB hAB => (hGpair A hA B hB hAB).1) hGclass
  let edge := fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))
  have hedgepre (j : F) : IsPreconnected (edge j) :=
    (hGcert j.val (hFG j.property)).2.2.2.1.image _ continuous_subtype_val.continuousOn
  have hedgeQc (j : F) : edge j ⊆ (S ∩ Ω) \ Ec := by
    rintro y ⟨u,hu,rfl⟩
    exact ⟨⟨u.property,hFrel j.val j.property hu⟩,
      fun hec => havoidE u hu.2 (Or.inl (Or.inl hec))⟩
  have hcounts (j : F) := hConst (edge j) (hedgepre j) (hedgeQc j)
  choose m hm using hcounts
  have hcurves (j : F) :
      ∃ (δ : ℝ → S) (p q : ℝ) (β : ℝ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ) (d : ℝ)
        (γ : Path (δ p : ℂ) (δ q : ℂ)),
        p < q ∧ ContinuousOn δ (Icc p q) ∧ InjOn δ (Icc p q) ∧
        j.val = δ '' Icc p q ∧ j.val \ (V : Set S) = δ '' Ioo p q ∧
        frontier (j.val \ (V : Set S)) = {δ p,δ q} ∧ δ p ≠ δ q ∧ δ p ∈ V ∧ δ q ∈ V ∧
        AnalyticOnNhd ℝ β (Icc p q) ∧ (∀ t ∈ Icc p q,deriv β t ≠ 0) ∧
        (∀ t ∈ Icc p q,β t = (δ t : ℂ)) ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧ d ≠ 0 ∧
        (∀ t ∈ Icc p q,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target) ∧
        (∀ t : ℝ,β t = e.symm (((d*t : ℝ) : ℂ)*Complex.I)) ∧
        (∀ t : I,γ t = (δ (p+(q-p)*(t : ℝ)) : ℂ)) ∧ Injective γ ∧
        range γ = (fun t => (δ t : ℂ)) '' Icc p q ∧
        γ '' Ioo (0 : I) 1 = (fun t => (δ t : ℂ)) '' Ioo p q ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ t : OnePoint ℂ)) univ ≤
          ∫⁻ t in Ioo p q,ENNReal.ofReal (2*‖deriv β t‖/(1+‖β t‖^2)) := by
    obtain ⟨_,_,_,_,_,_,_,δ,p,q,hpq,hδc,hδi,hclosed,hopen,hfr,hne,hpV,hqV,
      β,hβ,hβd,hsame,e₀,d,he,hei,hd,hdt,haxis,γ,hγ,hinj,hγclosed,hγopen,hvar⟩ :=
      hGcert j.val (hFG j.property)
    exact ⟨δ,p,q,β,e₀,d,γ,hpq,hδc,hδi,hclosed,hopen,hfr,hne,hpV,hqV,
      hβ,hβd,hsame,he,hei,hd,hdt,haxis,hγ,hinj,hγclosed,hγopen,hvar⟩
  choose δ p q β ec d γ hpq hδc hδi hclosed hopen hfr hne hpV hqV hβ hβd hsame
    he hei hd hdt haxis hγ hinj hγclosed hγopen hvar using hcurves
  have hβinj (j : F) : InjOn (β j) (Icc (p j) (q j)) := by
    intro v hv u hu huv
    apply hδi j hv hu
    apply Subtype.ext
    exact (hsame j v hv).symm.trans (huv.trans (hsame j u hu))
  have hEβ (j : F) : β j '' Ioo (p j) (q j) = edge j := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨δ j t,?_,(hsame j t (Ioo_subset_Icc_self ht)).symm⟩
      rw [hopen j]
      exact ⟨t,ht,rfl⟩
    · rintro ⟨u,hu,huy⟩
      rw [hopen j] at hu
      obtain ⟨t,ht,rfl⟩ := hu
      exact ⟨t,ht,(hsame j t (Ioo_subset_Icc_self ht)).trans huy⟩
  have hβpair : Pairwise (Disjoint on fun j : F => β j '' Ioo (p j) (q j)) := by
    intro i j hij
    change Disjoint (β i '' Ioo (p i) (q i)) (β j '' Ioo (p j) (q j))
    rw [hEβ i,hEβ j]
    exact hFpair hij
  have hβcover : (⋃ j : F,β j '' Ioo (p j) (q j)) = Q \ VV := by
    calc
      (⋃ j : F,β j '' Ioo (p j) (q j)) = ⋃ j : F,edge j := iUnion_congr hEβ
      _ = (S ∩ Ω) \ VV := hFcover
      _ = Q \ VV := by
        ext y
        constructor
        · intro hy
          refine ⟨⟨hy.1,?_⟩,hy.2⟩
          intro hyEp
          exact hy.2 (hEVc ⟨Or.inl (Or.inr hyEp),hy.1.1⟩)
        · exact fun hy => ⟨hy.1.1,hy.2⟩
  let Λ := fun j : F => ∫⁻ t in Ioo (p j) (q j),ENNReal.ofReal
    (2*‖deriv (β j) t‖/(1+‖β j t‖^2))
  have hΛ (j : F) : Λ j ≠ ∞ :=
    (MCWDClassification.analytic_spherical_speed_integral_lt_top (hpq j).le (hβ j)).ne
  let L := fun j : F => (Λ j).toReal
  have hLcast (j : F) : ENNReal.ofReal (L j) = Λ j := ENNReal.ofReal_toReal (hΛ j)
  let κ := fun y : ℂ => ({u ∈ circleMap 0 R '' Θ | f.representative u = y}.encard : ℝ≥0∞)
  have hκ (j : F) (v : ℝ) (hv : v ∈ Ioo (p j) (q j)) :
      κ (β j v) = (m j : ℝ≥0∞) := by
    have hpoint : β j v ∈ edge j := hEβ j ▸ ⟨v,hv,rfl⟩
    exact congrArg (fun n : ℕ∞ => (n : ℝ≥0∞)) (hm j (β j v) hpoint).2.2
  let α := fun i : Tidx => fun u : ℝ => (e i.val).symm ((u : ℂ)*Complex.I)
  have hcharts (i : Tidx) :
      AnalyticOnNhd ℂ (e i.val) (e i.val).source ∧
      AnalyticOnNhd ℂ (e i.val).symm (e i.val).target ∧
      (∀ w ∈ (e i.val).source,w ∈ S ↔ (e i.val w).re = 0) ∧
      ∀ u ∈ Ioo (-ε i.val) (ε i.val),(u : ℂ)*Complex.I ∈ (e i.val).target := by
    obtain ⟨_,he,hei,_,haxis,_,hI,_⟩ := hprofile i.val
    exact ⟨he,hei,haxis,fun u hu => (hI u hu).1⟩
  have hDomain (i : Tidx) :
      {u : ℝ | (u : ℂ)*Complex.I ∈ (e i.val).target} ∩ α i ⁻¹' D i =
        Ioo (-ε i.val) (ε i.val) ∩ α i ⁻¹' D i :=
    MCWDClassification.inverse_axis_physical_piece_parameter_domain_eq (e i.val)
      (Ioo (-ε i.val) (ε i.val)) (D i) (hcharts i).2.2.2
      (fun _ hw => (hDs i hw).2)
  have hOriginalFull : TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
      ∑' i : Tidx,∫⁻ u in {u : ℝ | (u : ℂ)*Complex.I ∈ (e i.val).target} ∩ α i ⁻¹' D i,
        κ (α i u) * ENNReal.ofReal (2*‖deriv (α i) u‖/(1+‖α i u‖^2)) := by
    refine hOriginal.trans ?_
    apply tsum_congr
    intro i
    exact congrArg (fun T : Set ℝ => ∫⁻ u in T,
      κ (α i u) * ENNReal.ofReal (2*‖deriv (α i) u‖/(1+‖α i u‖^2))) (hDomain i).symm
  have hregroup := MCWDClassification.countable_physical_integrals_eq_finite_ambient_edge_integrals
    (S := S) (Q := Q) (V := VV) (fun _ hy => hy.1.1) hVV
    D hDm hDd hDc (fun i : Tidx => e i.val)
    (fun i => (hcharts i).1) (fun i => (hcharts i).2.1) (fun i => (hcharts i).2.2.1)
    (fun i y hy => ⟨(hDs i hy).1,(hDs i hy).2.1⟩)
    β p q hβ hβd hβinj hβpair hβcover κ
  have hsum : TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) 0 R =
      ∑ j : F,(m j : ℝ≥0∞) * ENNReal.ofReal (L j) := by
    refine (hOriginalFull.trans hregroup).trans ?_
    refine (MCWDClassification.finite_ambient_edge_integrals_of_constant_natural_weight β p q κ m hκ).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x : ℝ≥0∞ => (m j : ℝ≥0∞) * x) (hLcast j).symm
  refine ⟨V,G,F,hZ,hEVc,hFG,hGcover,hGcert,hGpair,?_,hGclass,hFrel,hFpair,hFcover,
    p,q,β,m,L,?_,hsum⟩
  · intro A hA y hy
    exact ⟨havoidE y hy.2,(hGreg A hA y hy).2⟩
  · intro j
    refine ⟨δ j,ec j,d j,γ j,hpq j,hδc j,hδi j,hclosed j,hopen j,hfr j,hne j,hpV j,hqV j,
      hβ j,hβd j,hsame j,he j,hei j,hd j,hdt j,haxis j,hγ j,hinj j,hγclosed j,hγopen j,
      ENNReal.toReal_nonneg,hLcast j,?_,hm j⟩
    rw [hLcast j]
    exact hvar j
end WanderingDynamics.PlaneMeromorphicMap
