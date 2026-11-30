module
public import MCWDClassification.FiniteJordanAnalyticCoverHalfGerms
public import MCWDClassification.MeromorphicTargetLineCurveCover
public import MCWDClassification.MeromorphicTargetLinePhysicalImage
public import MCWDClassification.CompactAnalyticImageAxisSubdivision
public import MCWDClassification.MeromorphicRelativePhysicalFrontier
public import MCWDClassification.ExplicitOpenEdgeIntersections
public import MCWDClassification.AnalyticSphericalUnitPath
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Target-line version: no target PolygonalCircle or source-chart premise.
 Construct actual unit paths for EVERY edge of the WHOLE physical
boundary subdivision, with exact original carrier/open edge, analytic axis
parameter and factor-two spherical variation bound. All image corners,
relative/peripheral edge distinctions and prescribed vertices are retained.
The ambient analytic parameter is differentiated; the clamped carrier map
is only used through pointwise equality on the retained interval. No target
partition, metric/variation conclusion or radius sequence is input. -/
theorem forwardComponent_radial_cut_physical_unit_edges_of_target_lines
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (_hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (L : Finset (Set ℂ)) (hcover : frontier Ω ⊆ ⋃ B ∈ L,B)
    (hL : ∀ B ∈ L,IsClosed B ∧ ∀ p ∈ B,FunctionTheory.HasRegularAnalyticArcAt B p)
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
    (J : Finset (Set ℂ)) (hJ : ∀ B ∈ J,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ J,∀ B' ∈ J,B ≠ B' → Disjoint B B')
    (hfront : frontier (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a) = ⋃ B ∈ J,B) :
    let C := connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
    let S := f.representative '' frontier C
    ∃ E : Set ℂ,E.Finite ∧ ∀ W : Finset S,
    ∃ (V : Finset S) (F : Finset (Set S)),W ⊆ V ∧ (⋃ A ∈ F,A) = univ ∧
      (∀ A ∈ F,IsCompact A ∧ IsClosed A ∧ IsOpen (A \ (V : Set S)) ∧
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
      (∀ A ∈ F,∀ B ∈ F,A ≠ B → Disjoint (A \ (V : Set S)) (B \ (V : Set S)) ∧
        A ∩ B ⊆ (V : Set S)) ∧
      (∀ A ∈ F,∀ y ∈ A \ (V : Set S),y.val ∉ E ∧
        FunctionTheory.HasRegularAnalyticArcAt S y.val) ∧
      ∀ A ∈ F,(A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω) ∨
        (A \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Ω) := by
  classical
  let C := connectedComponentIn
    (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let S := f.representative '' frontier C
  let T : Set S := (Subtype.val : S → ℂ) ⁻¹' Ω
  obtain ⟨Lines,_,hK,hf,hd,hcoverSource,hcompact,hregularSource⟩ :=
    f.forwardComponent_radial_cut_extending_curve_cover_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL havoid a hR hcritical
  have hlocal := MCWDClassification.finite_jordan_analytic_cover_half_germs (frontier C)
    J hJ hdis hfront
    (fun i : Option Lines => i.elim (sphere (0 : ℂ) R) (fun B => f.representative ⁻¹' B.val))
    hcoverSource hcompact hregularSource
  obtain ⟨X,E₁,_,hE₁,_,_,hregular,_⟩ :=
    f.forwardComponent_radial_cut_physical_image_regular_off_finite_of_target_lines hn hz n hΩ hΩk hΩV
      L hcover hL P₀ hP₀ harcs havoid a hR hcritical hfinite
  obtain ⟨hSΩ,E₀,hE₀,_,hfrontT,_⟩ :=
    f.forwardComponent_relative_physical_frontier_finite hn hz n hΩ hΩk hΩV a R hfinite
  let E := E₁ ∪ E₀
  have hE : E.Finite := hE₁.union hE₀
  let E' : Set S := (Subtype.val : S → ℂ) ⁻¹' E
  have hE' : E'.Finite := hE.preimage (fun _ _ _ _ h => Subtype.ext h)
  let Efin : Finset S := hE'.toFinset
  dsimp only
  refine ⟨E,hE,?_⟩
  intro W
  obtain ⟨V,F,hWV,hcover,hcert,hpair⟩ :=
    MCWDClassification.compact_noncritical_analytic_image_axis_subdivision hK hf hd hlocal (W ∪ Efin)
  have havoidE (y : S) (hy : y ∉ (V : Set S)) : y.val ∉ E := by
    intro h
    exact hy (hWV (Finset.mem_union_right W (hE'.mem_toFinset.mpr h)))
  refine ⟨V,F,Finset.Subset.trans Finset.subset_union_left hWV,hcover,?_,hpair,?_,?_⟩
  · intro A hA
    obtain ⟨hAk,hAcl,hAo,hApre,hAdense,hAdis,hAfr,δ,p,q,hpq,hδc,hδi,hclosed,hopen,
      hfront,hne,hpV,hqV,β,hβ,hβd,hsame,e,d,he,hei,hd,hdt,haxis⟩ := hcert A hA
    obtain ⟨γ,hγ,hinj,hγclosed,hγopen,hvar⟩ :=
      MCWDClassification.analytic_spherical_interval_unit_path δ hpq hδc hδi hβ hsame
    exact ⟨hAk,hAcl,hAo,hApre,hAdense,hAdis,hAfr,δ,p,q,hpq,hδc,hδi,hclosed,hopen,
      hfront,hne,hpV,hqV,β,hβ,hβd,hsame,e,d,he,hei,hd,hdt,haxis,
      γ,hγ,hinj,hγclosed,hγopen,hvar⟩
  · intro A _ y hy
    have hyE := havoidE y hy.2
    exact ⟨hyE,hregular y.val y.property (fun h => hyE (Or.inl h))⟩
  · intro A hA
    obtain ⟨_,_,_,hconn,_,_,_,_⟩ := hcert A hA
    have hTo : IsOpen T := hΩ.preimage continuous_subtype_val
    have havoidT : Disjoint (A \ (V : Set S)) (frontier T) := by
      apply disjoint_left.mpr
      intro y hy hyT
      exact havoidE y hy.2 (Or.inr (hfrontT hyT))
    by_cases hmeet : ((A \ (V : Set S)) ∩ T).Nonempty
    · exact Or.inl (MCWDClassification.preconnected_subset_open_edge_of_avoiding_frontier
        hconn hTo havoidT hmeet)
    · right
      intro y hy
      rw [hΩ.frontier_eq]
      exact ⟨hSΩ y.property,(fun hyΩ => hmeet ⟨y,hy,hyΩ⟩)⟩
end WanderingDynamics.PlaneMeromorphicMap
